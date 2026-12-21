// Baselines for the R-OMSS comparison, not production index APIs.
// SPDX-License-Identifier: Apache-2.0
#pragma once

#include "../range/index.hpp"

namespace comparison {

using namespace omss;
using namespace omss::detail;

// Independent O(length) scan. An equal prefix minimum uses the last
// occurrence, giving the shortest suffix. Equal scores and lengths
// encountered later cannot have earlier starts.
inline Answer scan(const vector<i32>& a, u32 l, u32 r, Price x) {
    wide total = 0, smallest = 0;
    u32 start = l;
    Answer best{0,l,l};
    for (u32 j = l; j < r; ++j) {
        total += wide(a[j])*x.den - x.num;
        wide s = total-smallest;
        if (j == l || s > best.score ||
            (s == best.score && j+1-start < best.j-best.i))
            best = {s,start,j+1};
        if (total <= smallest) { smallest = total; start = j+1; }
    }
    return best;
}

inline void validate(u32 n, u32 l, u32 r, Price x) {
    if (l >= r || r > n || !x.den) throw std::invalid_argument("range or price");
}

// Repeats the tight explicit control in native.cpp, with instrumentation
// for catalog density. Do not edit the older archival benchmark sources:
// their digests describe the original run.
class Tight : public Array {
    vector<std::array<u32,5>> offsets_;
    vector<u32> values_;

    Summary visit(u32 v, u32 start, u32 m, u32 l, u32 r, Price x) const {
        if (l == start && r == start+m) {
            Summary answer;
            const auto& at = offsets_[v];
            for (u32 s : {P,S,U}) {
                if (s == U && at[4] != U) { answer[U] = answer[at[4]]; break; }
                auto record = [&](u32 k) -> Span {
                    u32 a = at[s];
                    if (s == P) return {l,l+values_[a+k]};
                    if (s == S) return {r-values_[a+k],r};
                    return {values_[a+2*k],values_[a+2*k+1]};
                };
                u32 lo = 0, hi = (at[s+1]-at[s])/(s == U ? 2 : 1);
                while (lo+1 < hi) {
                    u32 mid = (lo+hi)/2;
                    if (less(x,cross(record(mid-1),record(mid)))) hi = mid;
                    else lo = mid;
                }
                answer[s] = record(lo);
            }
            return answer;
        }
        if (m == block) return fringe(l,r,x);
        u32 mid = start+m/2;
        if (r <= mid) return visit(2*v,start,m/2,l,r,x);
        if (l >= mid) return visit(2*v+1,mid,m/2,l,r,x);
        return join(visit(2*v,start,m/2,l,mid,x),visit(2*v+1,mid,m/2,mid,r,x),x);
    }

public:
    u64 local_records = 0, unrestricted_records = 0;
    u32 root_records = 0;

    explicit Tight(const vector<i32>& a, u32 requested = 0)
        : Array(a,requested), offsets_(2*(cap/block)) {
        for (u32 v = 1; v < offsets_.size(); ++v) {
            u32 m = cap >> (width(v)-1);
            auto cat = catalogs(v*m-cap,m);
            if (v == 1) root_records = u32(cat[U].size());
            local_records += cat[P].size()+cat[S].size()+cat[U].size();
            unrestricted_records += cat[U].size();
            auto& at = offsets_[v];
            at[4] = alias(cat);
            for (u32 s : {P,S,U}) {
                at[s] = u32(values_.size());
                if (s == U && at[4] != U) break;
                for (Span z : cat[s]) {
                    if (s == U) { values_.push_back(z.i); values_.push_back(z.j); }
                    else values_.push_back(z.len());
                }
            }
            at[3] = u32(values_.size());
        }
        values_.shrink_to_fit();
    }

    Answer query(u32 l, u32 r, Price x) const {
        validate(n,l,r,x);
        auto z = visit(1,0,cap,l,r,x)[U];
        return {score(z,x),z.i,z.j};
    }

    Index::Bytes bytes() const {
        return {sizeof(*this),f.capacity()*sizeof(f[0]),offsets_.capacity()*sizeof(offsets_[0]),
                0,values_.capacity()*sizeof(values_[0])};
    }
};

// Sakai CPM 2024 §3.1, Algorithms 1–2. Store only bridge labels of
// the lower hulls. Temporary linked lists are spliced in place; a
// deleted vertex never returns in a coarser hull. Endpoints here are
// prefix positions 1..size (not array positions 0..size-1).
class SplitForest {
    struct Bridge { u32 left, right; };
    const Array& a_;
    u32 base_, size_;
    bool reverse_;
    vector<Bridge> bridges_;

    i64 prefix(u32 i) const {
        return reverse_ ? a_.f[base_+size_]-a_.f[base_+size_-i] : a_.f[base_+i]-a_.f[base_];
    }

    Price slope(u32 i, u32 j) const { return {prefix(j)-prefix(i),j-i}; }

    u32 tangent(u32 v, u32 l) const {
        u32 m = size_ >> (width(v)-1);
        u32 lo = v*m-size_+1, hi = lo+m-1;
        while (v < size_) {
            auto [p,q] = bridges_[v];
            if (hi < q || (lo <= p && !less(slope(l,q),slope(l,p)))) {
                hi = std::min(hi,p);
                v *= 2;
            } else {
                lo = std::max(lo,q);
                v = 2*v+1;
            }
        }
        return v-size_+1;
    }

public:
    SplitForest(const Array& a, u32 base, u32 m, bool rev)
        : a_(a),base_(base),size_(m),reverse_(rev),bridges_(m) {
        if (!m || (m & (m-1)) || base > a.cap || m > a.cap-base)
            throw std::invalid_argument("split forest block");
        vector<u32> prev(m+1), next(m+1), first(m), last(m);
        for (u32 i = 1; i <= m; ++i) first[i-1] = last[i-1] = i;
        for (u32 count = m/2; count; count /= 2)
            for (u32 j = 0; j < count; ++j) {
                u32 front = first[2*j], back = last[2*j+1];
                u32 p = last[2*j], q = first[2*j+1];
                for (;;) {
                    if (p != front && !less(slope(prev[p],p),slope(prev[p],q))) p = prev[p];
                    else if (q != back && !less(slope(p,next[q]),slope(q,next[q]))) q = next[q];
                    else break;
                }
                bridges_[count+j] = {p,q};
                next[p] = q;
                prev[q] = p;
                first[j] = front;
                last[j] = back;
            }
    }

    // Decompose [l+1,r] into complete subtrees. Each candidate is a
    // lower-hull tangent from the earlier prefix point (l, prefix(l)).
    u32 argmin(u32 l, u32 r) const {
        u32 best = l+1;
        Price val = slope(l,best);
        auto consider = [&](u32 v) {
            u32 i = tangent(v,l);
            Price x = slope(l,i);
            if (less(x,val)) { val = x; best = i; }
        };
        for (u32 u = size_+l, v = size_+r; u < v; u /= 2, v /= 2) {
            if (u & 1U) consider(u++);
            if (v & 1U) consider(--v);
        }
        return best;
    }
};

// Strictly increasing activation order. At an equal intersection the
// middle (longer than the third) segment is never chosen.
inline void push(const Array& a, vector<Span>& hull, Span z) {
    while (hull.size() > 1 &&
           !less(a.cross(hull[hull.size()-2],hull.back()),a.cross(hull.back(),z)))
        hull.pop_back();
    hull.push_back(z);
}

// Sakai §3.2, Algorithm 3 with the equal-threshold forest unfolded.
// Including all deletion vertices is safe: each is a valid interval;
// the proof in CROSSOVER.md shows that every positive canonical winner
// survives all deletions above it. A singleton seed and signed presence
// buckets extend this to nonempty zero/negative winners.
inline vector<Span> sakai_catalog(const Array& a, u32 base, u32 size) {
    SplitForest front(a,base,size,false), back(a,base,size,true);
    auto raw = [&](Span z) { return a.sum({base+z.i,base+z.j}); };
    vector<Span> bucket(size+1), pending{{0,size}};
    auto retain = [&](Span z) {
        auto& old = bucket[z.len()];
        if (!old.j || raw(z) > raw(old) || (raw(z) == raw(old) && z.i < old.i)) old = z;
    };
    for (u32 i = 0; i < size; ++i) retain({i,i+1});
    while (!pending.empty()) {
        Span z = pending.back();
        pending.pop_back();
        retain(z);
        if (z.len() == 1) continue;
        u32 p = front.argmin(z.i,z.j);
        u32 s = size-back.argmin(size-z.j,size-z.i);
        Price u{raw({z.i,p}),p-z.i}, v{raw({s,z.j}),z.j-s};
        u32 mid = less(v,u) ? s : p-1;
        if (z.i < mid) pending.push_back({z.i,mid});
        if (mid+1 < z.j) pending.push_back({mid+1,z.j});
    }
    vector<Span> hull;
    for (u32 k = size; k; --k) if (bucket[k].j)
        push(a,hull,{base+bucket[k].i,base+bucket[k].j});
    return hull;
}

inline vector<Span> edge(const Array& a, u32 l, u32 m, bool suffix) {
    vector<Span> hull;
    for (u32 k = m; k; --k)
        push(a,hull,suffix ? Span{l+m-k,l+m} : Span{l,l+k});
    return hull;
}

inline Price breakpoint(const Array& a,const vector<Span>& h,u32 half) {
    auto it = std::partition_point(h.begin(),h.end(),[&](Span z) { return z.len() > half; });
    // On an unbounded price domain both the longest and the
    // singleton occur for a nontrivial node.
    if (it == h.begin() || it == h.end()) throw std::logic_error("SBST switch missing");
    return a.cross(*(it-1),*it);
}

enum class CatalogBuild { linear, sakai };

// Jo–Köppl arXiv v1 §3: prefix/suffix switch trees and one explicit
// unrestricted catalog per canonical node. All builders and indexed
// queries have the same semantics, including nonempty sign extension
// and earliest start. The primary-source scope and deviations are
// stated in CROSSOVER.md.
class Jk : public Array {
    struct Cell {
        i64 pre = 0, suf = 0;
        u32 pre_den = 0, suf_den = 0;
        u32 begin = 0, end = 0;
    };
    vector<Cell> nodes_;
    vector<i64> num_;
    vector<u32> den_, begin_, length_;

    u32 endpoint(u32 v, u32 l, u32 m, Price x, bool suffix) const {
        while (m > block) {
            auto& c = nodes_[v];
            Price cut = suffix ? Price{c.suf,c.suf_den} : Price{c.pre,c.pre_den};
            bool longer = less(x,cut);
            // Prefix moves left on equality; suffix moves right.
            bool right = suffix ? !longer : longer;
            m /= 2;
            l += right ? m : 0;
            v = 2*v+u32(right);
        }
        i64 raw = 0;
        wide top = 0;
        u32 j = suffix ? l+m-1 : l+1;
        for (u32 k = 1; k <= m; ++k) {
            u32 p = suffix ? l+m-k : l+k-1;
            raw += f[p+1]-f[p];
            wide value = wide(raw)*x.den - wide(k)*x.num;
            if (k == 1 || value > top) { top = value; j = suffix ? p : p+1; }
        }
        return j;
    }

    Span winner(u32 v, Price x) const {
        u32 l = nodes_[v].begin, r = nodes_[v].end;
        while (l+1 < r) {
            u32 m = (l+r)/2;
            if (less(x,{num_[m],den_[m]})) r = m;
            else l = m;
        }
        return {begin_[l],begin_[l]+length_[l]};
    }

    Summary visit(u32 v, u32 start, u32 m, u32 l, u32 r, Price x) const {
        if (l == start && r == start+m) return read(v,l,m,x);
        if (m == block) return fringe(l,r,x);
        u32 mid = start+m/2;
        if (r <= mid) return visit(2*v,start,m/2,l,r,x);
        if (l >= mid) return visit(2*v+1,mid,m/2,l,r,x);
        return join(visit(2*v,start,m/2,l,mid,x),visit(2*v+1,mid,m/2,mid,r,x),x);
    }

    Summary read(u32 v,u32 l,u32 m,Price x) const {
        return {Span{l,endpoint(v,l,m,x,false)}, Span{endpoint(v,l,m,x,true),l+m}, winner(v,x)};
    }

public:
    u64 unrestricted_records = 0;
    u32 root_records = 0;

    Jk(const vector<i32>& a, CatalogBuild builder, u32 requested = 0)
        : Array(a,requested), nodes_(2*(cap/block)) {
        for (u32 v = 1; v < nodes_.size(); ++v) {
            auto& c = nodes_[v];
            auto m = cap >> (width(v)-1), l = v*m-cap;
            Catalogs h;
            if (builder == CatalogBuild::linear) h = catalogs(l,m);
            else {
                if (m > block) { h[P] = edge(*this,l,m,false); h[S] = edge(*this,l,m,true); }
                h[U] = sakai_catalog(*this,l,m);
            }
            if (m > block) {
                auto p = breakpoint(*this,h[P],m/2), s = breakpoint(*this,h[S],m/2);
                c.pre = p.num; c.pre_den = p.den;
                c.suf = s.num; c.suf_den = s.den;
            }
            auto& u = h[U];
            c.begin = u32(num_.size());
            if (v == 1) root_records = u32(u.size());
            for (u32 j = 0; j < u.size(); ++j) {
                Price key = j ? cross(u[j-1],u[j]) : Price{0,0};
                num_.push_back(key.num);
                den_.push_back(key.den);
                begin_.push_back(u[j].i);
                length_.push_back(u[j].len());
            }
            c.end = u32(num_.size());
        }
        unrestricted_records = num_.size();
        num_.shrink_to_fit(); den_.shrink_to_fit();
        begin_.shrink_to_fit(); length_.shrink_to_fit();
    }

    Summary at_node(u32 v, Price x) const {
        u32 m = cap >> (width(v)-1);
        return read(v,v*m-cap,m,x);
    }

    Answer query(u32 l, u32 r, Price x) const {
        validate(n,l,r,x);
        u32 m = r-l;
        // A single canonical cover node needs only the U catalog.
        Span z = m >= block && !(m & (m-1)) && !(l & (m-1)) ?
                 winner((cap+l)/m,x) : visit(1,0,cap,l,r,x)[U];
        return {score(z,x),z.i,z.j};
    }

    Index::Bytes bytes() const {
        return {sizeof(*this),f.capacity()*sizeof(f[0]),nodes_.capacity()*sizeof(nodes_[0]),0,
                num_.capacity()*sizeof(num_[0])+(den_.capacity()+begin_.capacity()+
                length_.capacity())*sizeof(u32)};
    }
};

}  // namespace comparison
