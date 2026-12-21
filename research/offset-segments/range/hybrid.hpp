// Opt-in experiment: budget-guarded explicit catalogs and packed fallback.
// SPDX-License-Identifier: Apache-2.0
#pragma once

#include "index.hpp"
#include <memory>
#include <variant>

namespace omss::experiment {

namespace d = omss::detail;
using d::i32;
using d::u32;
using d::u64;
using d::vector;

enum class Route { scan, catalog, tree };

struct Trace {
    Route route = Route::tree;
    QueryStats walk;
    u32 samples = 0, catalog = 0;
};

// We separately charge O(1) per visited node and O(B) at at most
// two fringes. These weights are solely the sum of bisection probes.
struct CoverBudget {
    u32 full, prefix, suffix, any;

    static CoverBudget leaf(u32 w) { return {w,w,w,w}; }

    static CoverBudget join(u32 w,CoverBudget left,CoverBudget right) {
        return {w,std::max({w,left.prefix,left.full+right.prefix}),
                 std::max({w,right.suffix,left.suffix+right.full}),
                 std::max({w,left.any,right.any,left.suffix+right.prefix})};
    }
};

enum class Refusal { none, disabled, words, probes, density };

struct Policy {
    u32 words_per_item = 4;
    u32 probes_per_level = 24;
    bool sample_root = true;
    bool density_pilot = true;
};

struct BuildInfo {
    Refusal reason = Refusal::disabled;
    u32 words = 0, probe_bound = 0;  // number written and last measured potential
    u64 catalog_items = 0;          // sum of visited block lengths, not CPU instructions
    u32 pilot_items = 0;            // input elements processed by the optional pilot
};

namespace impl {

inline void validate(u32 n,u32 l,u32 r,Price x,Trace* trace) {
    if (!(l < r && r <= n && x.den)) throw std::invalid_argument("range or price");
    if (trace) *trace = {};
}

inline void route(Trace* trace,Route r) { if (trace) trace->route = r; }

inline bool dyadic(u32 l,u32 m) { return !(m & (m-1)) && !(l & (m-1)); }

inline Answer scan(const d::Array& a,u32 l,u32 r,Price x,Trace* trace) {
    route(trace,Route::scan);
    if (trace) trace->walk.fringe = r-l;
    d::wide sum = 0;
    u32 start = l;
    Answer best{0,l,l};
    for (u32 j = l; j < r; ++j) {
        if (sum <= 0) { start = j; sum = 0; }
        sum += d::wide(a.f[j+1]-a.f[j])*x.den-x.num;
        if (j == l || sum > best.score ||
            (sum == best.score && j+1-start < best.j-best.i))
            best = {sum,start,j+1};
    }
    return best;
}

template<class Record> d::Span search(const d::Array& a,u32 count,Price x,Record rec,Trace* t) {
    u32 lo = 0, hi = count;
    while (lo+1 < hi) {
        if (t) ++t->catalog;
        u32 mid = (lo+hi)/2;
        if (d::less(x,a.cross(rec(mid-1),rec(mid)))) hi = mid;
        else lo = mid;
    }
    return rec(lo);
}

// Speculative single-owner arena. Only an initialized prefix is read.
// A failed attempt is destroyed *before* a packed allocation is made.
class Sparse : public d::Array {
    using Offsets = std::array<u32,5>;
    vector<Offsets> nodes_;
    std::unique_ptr<u32[]> values_;
    u32 allocated_, used_ = 0;

    u32 write(u32 v,u32 l,u32 m,BuildInfo& report) {
        report.catalog_items += m;
        auto cat = catalogs(l,m);
        const u32 share = alias(cat);
        auto required = cat[d::P].size()+cat[d::S].size();
        if (share == d::U) required += 2*cat[d::U].size();
        if (required > allocated_-used_) {
            report.reason = Refusal::words;
            return 0;
        }
        auto& at = nodes_[v];
        at[4] = share;
        u32 weight = 0;
        for (u32 s : {d::P,d::S,d::U}) {
            at[s] = used_;
            if (s == d::U && share != d::U) break;
            weight += d::width(u32(cat[s].size())-1);
            for (auto z : cat[s]) {
                if (s == d::U) { values_[used_++] = z.i; values_[used_++] = z.j; }
                else values_[used_++] = z.len();
            }
        }
        at[3] = used_;
        report.words = used_;
        return weight;
    }

    CoverBudget build(u32 v,u32 l,u32 m,u32 ceiling,BuildInfo& report) {
        // The entire local catalog in write() is gone before either call.
        u32 w = write(v,l,m,report);
        if (report.reason != Refusal::none) return {};
        auto q = CoverBudget::leaf(w);
        if (m > block) {
            auto a = build(2*v,l,m/2,ceiling,report);
            if (report.reason != Refusal::none) return {};
            auto b = build(2*v+1,l+m/2,m/2,ceiling,report);
            if (report.reason != Refusal::none) return {};
            q = CoverBudget::join(w,a,b);
        }
        report.probe_bound = q.any;
        if (q.any > ceiling) report.reason = Refusal::probes;
        return q;
    }

    d::Span get(u32 v,u32 l,u32 r,u32 s,Price x,Trace* t) const {
        auto at = nodes_[v];
        if (s == d::U) s = at[4];
        return search(*this,(at[s+1]-at[s])/(s == d::U ? 2 : 1),x,[&](u32 i) -> d::Span {
            auto p = at[s];
            if (s == d::P) return {l,l+values_[p+i]};
            if (s == d::S) return {r-values_[p+i],r};
            return {values_[p+2*i],values_[p+2*i+1]};
        },t);
    }

    d::Summary visit(u32 v,u32 a,u32 m,u32 l,u32 r,Price x,Trace* t) const {
        if (t) ++t->walk.visits;
        if (l == a && r == a+m) {
            auto p = get(v,l,r,d::P,x,t), s = get(v,l,r,d::S,x,t);
            u32 u = nodes_[v][4];
            return {p,s,u == d::P ? p : u == d::S ? s : get(v,l,r,d::U,x,t)};
        }
        if (m == block) {
            if (t) t->walk.fringe += r-l;
            return fringe(l,r,x);
        }
        u32 mid = a+m/2;
        if (r <= mid) return visit(2*v,a,m/2,l,r,x,t);
        if (l >= mid) return visit(2*v+1,mid,m/2,l,r,x,t);
        auto u = visit(2*v,a,m/2,l,mid,x,t);
        return join(u,visit(2*v+1,mid,m/2,mid,r,x,t),x);
    }

public:
    Sparse(const vector<i32>& a,u32 requested,Policy policy,BuildInfo& report)
        : Array(a,requested),allocated_(policy.words_per_item*n) {
        const u32 m = cap/64;
        if (policy.density_pilot && m >= 256) {
            // A cheap rejection heuristic, never an acceptance proof.
            // Test two disjoint complete blocks of the *actual* input.
            auto dense = [&](u32 l) {
                report.pilot_items += m;
                auto c = catalogs(l,m);
                return c[d::P].size()+c[d::S].size()+c[d::U].size() > m/4;
            };
            if (dense(0) || dense((n/m-1)*m)) {
                report.reason = Refusal::density;
                return;
            }
        }
        nodes_.resize(2*(cap/block));
        values_.reset(new u32[allocated_]);
        report.reason = Refusal::none;
        build(1,0,cap,policy.probes_per_level*d::width(cap),report);
        if (report.reason == Refusal::none && used_ != allocated_) {
            std::unique_ptr<u32[]> tight(new u32[used_]);
            std::copy_n(values_.get(),used_,tight.get());
            values_ = std::move(tight);
            allocated_ = used_;
        }
    }

    Answer query(u32 l,u32 r,Price x,Trace* t) const {
        validate(n,l,r,x,t);
        u32 m = r-l;
        if (m <= block) return scan(*this,l,r,x,t);
        d::Span z;
        if (dyadic(l,m)) {
            route(t,Route::catalog);
            z = get((cap+l)/m,l,r,d::U,x,t);
        } else z = visit(1,0,cap,l,r,x,t)[d::U];
        return {score(z,x),z.i,z.j};
    }

    Index::Bytes bytes() const {
        return {sizeof(*this),f.capacity()*sizeof(f[0]),nodes_.capacity()*sizeof(nodes_[0]),
                0,allocated_*sizeof(u32)};
    }
};

}  // namespace impl

// Same cascade and payload as Index; change only query entry and add
// an optional root sample. Samples are drawn from the final packed
// keys, so a failed sample never skips a right-active tie.
class FastPacked : private d::Impl {
    static constexpr u32 stride = 64;
    vector<Price> samples_;

public:
    explicit FastPacked(const vector<i32>& a,u32 requested = 0,bool sample = true)
        : Impl(a,requested,nullptr) {
        u32 count = nodes[1].size/stride;
        if (sample && count >= 4) {
            samples_.reserve(count);
            for (u32 j = 1; j <= count; ++j) samples_.push_back(key(1,j*stride-1));
        }
    }

    u32 block_size() const { return block; }
    u32 height() const { return d::width(cap)-1; }
    u32 samples() const { return u32(samples_.size()); }

    Index::Bytes bytes() const {
        return {sizeof(*this),f.capacity()*sizeof(f[0]),nodes.capacity()*sizeof(nodes[0]),
                dirs.capacity()*sizeof(dirs[0]),
                pool.words.capacity()*sizeof(pool.words[0])+samples_.capacity()*sizeof(Price)};
    }

    Answer query(u32 l,u32 r,Price x,Trace* t = nullptr) const {
        impl::validate(n,l,r,x,t);
        u32 m = r-l;
        if (m <= block) return impl::scan(*this,l,r,x,t);
        if (impl::dyadic(l,m)) {
            impl::route(t,Route::catalog);
            u32 v = (cap+l)/m, kind = nodes[v].unrestricted;
            u32 count = nodes[v].source.rank(pool,kind,nodes[v].size);
            auto z = impl::search(*this,count,x,[&](u32 i) { return interval(v,kind,i); },t);
            return {score(z,x),z.i,z.j};
        }
        u32 lo = 0, hi = nodes[1].size;
        if (!samples_.empty()) {
            auto u = std::upper_bound(samples_.begin(),samples_.end(),x,[&](Price a,Price b) {
                if (t) ++t->samples;
                return d::less(a,b);
            });
            lo = u32(u-samples_.begin())*stride;
            hi = std::min(hi,lo+stride);
        }
        while (lo < hi) {
            if (t) ++t->walk.root;
            u32 mid = (lo+hi)/2;
            if (d::less(x,key(1,mid))) hi = mid;
            else lo = mid+1;
        }
        auto z = visit(1,0,cap,lo,l,r,x,t ? &t->walk : nullptr)[d::U];
        return {score(z,x),z.i,z.j};
    }
};

class HybridIndex {
    // At most one allocation regime is live, not two resident indexes.
    std::variant<std::monostate,impl::Sparse,FastPacked> impl_;
    BuildInfo info_;

public:
    explicit HybridIndex(const vector<i32>& a,u32 requested = 0,Policy policy = {}) {
        if (policy.words_per_item > 32 || policy.probes_per_level > 32)
            throw std::invalid_argument("hybrid limit constants");
        if (policy.words_per_item) {
            impl::Sparse attempt(a,requested,policy,info_);
            if (info_.reason == Refusal::none) {
                impl_.emplace<impl::Sparse>(std::move(attempt));
                return;
            }
        }
        impl_.emplace<FastPacked>(a,requested,policy.sample_root);
    }

    const BuildInfo& info() const { return info_; }
    bool explicit_mode() const { return std::holds_alternative<impl::Sparse>(impl_); }
    u32 root_samples() const {
        if (auto* p = std::get_if<FastPacked>(&impl_)) return p->samples();
        return 0;
    }

    u32 block() const {
        if (auto* p = std::get_if<impl::Sparse>(&impl_)) return p->block;
        return std::get<FastPacked>(impl_).block_size();
    }

    u32 height() const {
        if (auto* p = std::get_if<impl::Sparse>(&impl_)) return d::width(p->cap)-1;
        return std::get<FastPacked>(impl_).height();
    }

    Index::Bytes bytes() const {
        auto b = explicit_mode() ? std::get<impl::Sparse>(impl_).bytes() :
                                  std::get<FastPacked>(impl_).bytes();
        b.object = sizeof(*this);
        return b;
    }

    Answer query(u32 l,u32 r,Price x,Trace* t = nullptr) const {
        if (auto* p = std::get_if<impl::Sparse>(&impl_)) return p->query(l,r,x,t);
        return std::get<FastPacked>(impl_).query(l,r,x,t);
    }
};

}  // namespace omss::experiment
