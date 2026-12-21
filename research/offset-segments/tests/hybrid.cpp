// Differential and resource regression tests for the experimental gate.
// SPDX-License-Identifier: Apache-2.0
#include "../range/hybrid.hpp"

#include <cstdlib>
#include <iostream>
#include <random>
#include <string>

using namespace omss;
using namespace omss::detail;
using namespace omss::experiment;

[[noreturn]] static void fail(const char* x) { throw std::logic_error(x); }
static void check(bool b,const char* x) { if (!b) fail(x); }

static bool same(Answer a, Answer b) { return a.score == b.score && a.i == b.i && a.j == b.j; }

static Answer brute(const vector<i32>& a,u32 l,u32 r,Price x) {
    Answer best{0,l,l};
    for (u32 j = l; j < r; ++j) {
        wide s = 0;
        for (u32 k = j; k < r; ++k) {
            s += wide(a[k])*x.den-x.num;
            if (best.i == best.j || s > best.score ||
                (s == best.score && k+1-j < best.j-best.i))
                best = {s,j,k+1};
        }
    }
    return best;
}

static Answer kadane(const vector<i32>& a,u32 l,u32 r,Price x) {
    wide cur = 0;
    u32 start = l;
    Answer best{0,l,l};
    for (u32 j = l; j < r; ++j) {
        if (cur <= 0) { start = j; cur = 0; }
        cur += wide(a[j])*x.den-x.num;
        if (best.i == best.j || cur > best.score ||
            (cur == best.score && j+1-start < best.j-best.i))
            best = {cur,start,j+1};
    }
    return best;
}

static const vector<Price> stress{
    {INT64_MIN,1}, {INT64_MIN,UINT32_MAX}, {INT64_MAX,1}, {INT64_MAX,UINT32_MAX},
    {i64(INT32_MIN)*UINT32_MAX-1, UINT32_MAX}, {i64(INT32_MAX)*UINT32_MAX+1, UINT32_MAX},
    {-3,2}, {-1,1}, {-1,2}, {0,1}, {1,2}, {1,1}, {3,2}
};

static vector<Price> intersections(const vector<i32>& a,u32 l,u32 r) {
    vector<Price> xs = stress;
    for (u32 i = l; i < r; ++i) {
        i64 s = 0;
        for (u32 j = i+1; j <= r; ++j) {
            s += a[j-1];
            for (u32 k = l; k < r; ++k) {
                i64 t = 0;
                for (u32 z = k+1; z <= r; ++z) {
                    t += a[z-1];
                    if (j-i > z-k) {
                        auto d = j-i-(z-k);
                        xs.insert(xs.end(), {{s-t,d}, {41*(s-t)-1,41*d}, {41*(s-t)+1,41*d}});
                    }
                }
            }
        }
    }
    std::sort(xs.begin(),xs.end(),less);
    xs.erase(std::unique(xs.begin(),xs.end(),[](Price a1,Price b) {
        return !less(a1,b) && !less(b,a1);
    }),xs.end());
    return xs;
}

static u64 cover_checks() {
    // At every subtree, compare the certificate to independent
    // iterative dyadic covers over all valid local endpoints.
    std::mt19937_64 g(20261230);
    u64 checked = 0;
    for (u32 n : {1U,2U,4U,8U,16U,32U,64U})
        for (u32 k = 0; k < 64; ++k) {
            vector<CoverBudget> b(2*n);
            for (u32 i = 2*n-1; i; --i) {
                u32 w = u32(g()%113);
                b[i] = i >= n ? CoverBudget::leaf(w) : CoverBudget::join(w,b[2*i],b[2*i+1]);
            }
            for (u32 v = 1; v < b.size(); ++v) {
                u32 m = n >> (width(v)-1), base = v*m-n;
                for (u32 l = base; l < base+m; ++l)
                    for (u32 r = l+1; r <= base+m; ++r) {
                        u32 steps = 0;
                        for (u32 x = l+n,y = r+n; x < y; x /= 2,y /= 2) {
                            if (x%2) steps += b[x++].full;
                            if (y%2) steps += b[--y].full;
                        }
                        check(steps <= b[v].any,"cover upper bound");
                        if (l == base) check(steps <= b[v].prefix,"prefix upper bound");
                        if (r == base+m) check(steps <= b[v].suffix,"suffix upper bound");
                        ++checked;
                    }
            }
        }
    // A linear total quantity can concentrate in one dyadic suffix cover.
    // Charge sizes 2^h,...,1 at the disjoint siblings on the left spine.
    u32 h = 16, n = 1U << h;
    vector<CoverBudget> b(2*n);
    for (u32 j = 0; j < h; ++j) b[(2U<<j)+1].full = h-1-j;
    for (u32 j = 2*n-1; j; --j) {
        u32 w = b[j].full;
        b[j] = j >= n ? CoverBudget::leaf(w) : CoverBudget::join(w,b[2*j],b[2*j+1]);
    }
    check(b[1].any >= h*(h-1)/2,"dyadic-spine sum not charged");
    return checked;
}

struct Counts { u64 q = 0, scan = 0, local = 0, cascade = 0, explicit_q = 0, cache = 0; };

template<class Oracle>
static void run(const vector<i32>& a,u32 requested,const Oracle& oracle,bool all,Counts& c) {
    FastPacked fast(a,requested,false), sampled(a,requested,true);
    HybridIndex gate(a,requested), force_packed(a,requested,{0,12,true});
    check(!force_packed.explicit_mode(),"disable explicit");
    check(gate.info().words <= 4*a.size(),"endpoint pool gate");
    if (gate.explicit_mode())
        check(gate.info().probe_bound <= 24*(1+gate.height()),"accepted certificate");
    auto probe = [&](u32 l,u32 r,Price x) {
        Trace f{}, k{}, t{};
        auto expected = oracle(l,r,x);
        check(same(fast.query(l,r,x,&f),expected),"packed shortcut differs");
        check(same(sampled.query(l,r,x,&k),expected),"root sample differs");
        check(same(gate.query(l,r,x,&t),expected),"adaptive differs");
        check(same(force_packed.query(l,r,x),expected),"forced packed differs");
        if (r-l <= gate.block()) {
            check(f.route == Route::scan && k.route == Route::scan && t.route == Route::scan,
                  "short guard");
            ++c.scan;
        } else if (!((r-l)&(r-l-1)) && !(l&(r-l-1))) {
            check(f.route == Route::catalog && k.route == Route::catalog && t.route == Route::catalog,
                  "aligned guard");
            ++c.local;
        } else {
            check(f.route == Route::tree && k.route == Route::tree && t.route == Route::tree,
                  "general cover");
            ++c.cascade;
        }
        check(f.walk.visits <= 4*gate.height()+1 && k.walk.visits <= 4*gate.height()+1
              && t.walk.visits <= 4*gate.height()+1,"visit budget");
        check(f.walk.fringe <= 2*gate.block() && k.walk.fringe <= 2*gate.block() &&
              t.walk.fringe <= 2*gate.block(),"fringe budget");
        if (gate.explicit_mode()) {
            check(t.catalog <= gate.info().probe_bound,"explicit actual path must fit certificate");
            ++c.explicit_q;
        }
        if (k.samples) {
            check(k.walk.root <= 7 && k.samples <= gate.height()+4,"narrowed root window");
            ++c.cache;
        }
        ++c.q;
    };
    if (all) {
        for (u32 l = 0; l < a.size(); ++l)
            for (u32 r = l+1; r <= a.size(); ++r)
                for (auto x : intersections(a,l,r)) probe(l,r,x);
    } else {
        std::mt19937_64 rng(20261231);
        u32 n = u32(a.size());
        for (u32 i = 0; i < 96; ++i) {
            u32 l = 0, r = n;
            if (i%6 == 1) { l = 1; r = n-1; }
            else if (i%6 == 2) { l = u32(rng()%n); r = std::min(n,l+1+u32(rng()%32)); }
            else if (i%6 == 3) {
                u32 m = gate.block();
                l = m*u32(rng()%(n/m)); r = l+m;
            } else if (i%6 >= 4) {
                l = u32(rng()%n); r = l+1+u32(rng()%(n-l));
            }
            for (auto x : stress) probe(l,r,x);
            i64 v = a[rng()%n];
            probe(l,r,{3*v-1,3}); probe(l,r,{v,1}); probe(l,r,{3*v+1,3});
        }
    }
}

static void modes() {
    vector<i32> a(8192);
    for (u32 j = 0; j < a.size(); ++j) a[j] = i32(j);
    HybridIndex no_words(a,0,{1,32,true}), no_probes(a,0,{32,1,true});
    check(!no_words.explicit_mode() && no_words.info().reason == Refusal::words,"force word refusal");
    check(!no_probes.explicit_mode() && no_probes.info().reason == Refusal::probes,"force probe refusal");
    std::fill(a.begin(),a.end(),-1);
    HybridIndex sparse(a);
    check(sparse.explicit_mode() && sparse.info().reason == Refusal::none,"select small catalogs");
    check(same(sparse.query(1,8191,{0,1}),{-1,1,2}),"negative flat and earliest");
    // Same-size dense workload rejected without arena or whole-tree work.
    vector<i32> island(32768);
    for (u32 j = 0; j < island.size(); ++j) island[j] = i32(j);
    HybridIndex dense(island);
    check(dense.info().reason == Refusal::density && dense.info().words == 0 &&
          dense.info().catalog_items == 0,"cheap early rejection");
    // Make both pilot blocks flat. A misleading pilot cannot authorize
    // this dense middle: the exact word/probe gate remains in force.
    for (u32 j = 0; j < island.size(); ++j)
        if (j < 8192 || 24576 <= j) island[j] = 0;
    HybridIndex missed(island);
    auto reason = missed.info().reason;
    check(!missed.explicit_mode() && (reason == Refusal::words || reason == Refusal::probes)
          && missed.info().catalog_items > 0,"sparse pilot, dense interior");
    check(same(missed.query(1,32767,{-1,2}),kadane(island,1,32767,{-1,2})),
          "false pilot acceptance would lose safety");
    auto expect = [](auto&& f) {
        try { f(); } catch (const std::invalid_argument&) { return; }
        fail("invalid input accepted");
    };
    expect([] { HybridIndex x({}); });
    expect([] { HybridIndex x({1,2,3},3); });
    expect([] { HybridIndex x({1,2,3},0,{33,1,true}); });
    expect([&] { (void)sparse.query(0,0,{0,1}); });
    expect([&] { (void)sparse.query(0,1,{0,0}); });
    expect([&] { (void)sparse.query(0,8193,{1,1}); });
}

int main(int argc,char** argv) {
    bool full = argc==2 && std::string(argv[1])=="--full";
    if (argc != 1 && !full) return EXIT_FAILURE;
    u64 covers = cover_checks();
    modes();
    Counts count;
    u32 variants = 1;
    for (u32 n = 1; n <= (full ? 7U : 5U); ++n) {
        variants *= 3;
        for (u32 j = 0; j < variants; ++j) {
            vector<i32> a(n);
            u32 c = j;
            for (auto& k : a) { k = i32(c%3)-1; c /= 3; }
            for (u32 block : {0U,1U})
                run(a,block,[&](u32 l,u32 r,Price x) { return brute(a,l,r,x); },true,count);
        }
    }
    std::mt19937_64 rng(20261229);
    for (u32 n : {65U,513U,4097U,65539U}) {
        if (!full && n>513) break;
        for (u32 kind = 0; kind < 5; ++kind) {
            vector<i32> a(n);
            for (u32 j = 0; j < n; ++j)
                a[j] = kind==0 ? i32(j)-(j%32==31 ? 3 : 0) :
                       kind==1 ? i32(i64(rng()>>32)+INT32_MIN) :
                       kind==2 ? (j%2 ? INT32_MIN : INT32_MAX) :
                       kind==3 ? INT32_MIN : i32(j%31)-15;
            run(a,0,[&](u32 l,u32 r,Price x) { return kadane(a,l,r,x); },false,count);
        }
    }
    check(count.scan && count.local && count.cascade && count.explicit_q && count.cache,"branch coverage");
    std::cout << "PASS cover=" << covers << " queries=" << count.q << " scan=" << count.scan
              << " aligned=" << count.local << " tree=" << count.cascade << " explicit="
              << count.explicit_q << " sampled_root=" << count.cache << '\n';
}
