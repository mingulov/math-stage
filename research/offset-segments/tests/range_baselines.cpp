// Independent adversarial checks of the comparison indexes.
// SPDX-License-Identifier: Apache-2.0
#include "../bench/range_baselines.hpp"

#include <cstdlib>
#include <iostream>
#include <random>
#include <string>

using namespace comparison;

[[noreturn]] static void die(const char* msg) { throw std::logic_error(msg); }

static bool same(Answer a, Answer b) {
    return a.score == b.score && a.i == b.i && a.j == b.j;
}

static Answer oracle(const vector<i32>& a, u32 l, u32 r, Price x) {
    Answer best{0, l, l};
    for (u32 j = l; j < r; ++j) {
        wide s = 0;
        for (u32 k = j; k < r; ++k) {
            s += wide(a[k])*x.den - x.num;
            if (best.i == best.j || s > best.score ||
                (s == best.score && k+1-j < best.j-best.i))
                best = {s, j, k+1};
        }
    }
    return best;
}

static Summary anchored_oracle(const vector<i32>& a, u32 l, u32 r, Price x) {
    Span p{l,l+1}, s{r-1,r};
    wide tot = 0, hi = wide(a[l])*x.den-x.num;
    for (u32 j = l; j < r; ++j) {
        tot += wide(a[j])*x.den-x.num;
        if (tot > hi) { hi = tot; p.j = j+1; }
    }
    tot = 0;
    hi = wide(a[r-1])*x.den-x.num;
    for (u32 j = r; j > l; --j) {
        tot += wide(a[j-1])*x.den-x.num;
        if (tot > hi) { hi = tot; s.i = j-1; }
    }
    auto z = oracle(a,l,r,x);
    return {p,s,Span{z.i,z.j}};
}

static bool spans(Span a, Span b) { return a.i == b.i && a.j == b.j; }
static bool summaries(Summary a, Summary b) {
    return spans(a[P],b[P]) && spans(a[S],b[S]) && spans(a[U],b[U]);
}

struct Count {
    u64 minima = 0, catalogs = 0, summaries = 0, queries = 0;
    u64 positive = 0, zero = 0, negative = 0, signed_extreme = 0;
};

static const vector<Price> stress{
    {INT64_MIN, 1}, {INT64_MIN, UINT32_MAX}, {INT64_MAX, 1}, {INT64_MAX, UINT32_MAX},
    {i64(INT32_MIN)*UINT32_MAX-1, UINT32_MAX}, {i64(INT32_MAX)*UINT32_MAX+1, UINT32_MAX},
    {-3,2}, {-1,1}, {-1,2}, {0,1}, {1,2}, {1,1}, {3,2}
};

static vector<Price> points(const vector<i32>& a,u32 l,u32 r) {
    vector<Price> alpha = stress;
    for (u32 i = l; i < r; ++i) {
        i64 s = 0;
        for (u32 j = i+1; j <= r; ++j) {
            s += a[j-1];
            for (u32 k = l; k < r; ++k) {
                i64 t = 0;
                for (u32 m = k+1; m <= r; ++m) {
                    t += a[m-1];
                    if (j-i > m-k) {
                        i64 u = s-t;
                        u32 d = j-i-(m-k);
                        // At, left and right of all pairwise intersections.
                        alpha.insert(alpha.end(), {{u,d}, {u*67-1,d*67}, {u*67+1,d*67}});
                    }
                }
            }
        }
    }
    std::sort(alpha.begin(),alpha.end(),omss::detail::less);
    alpha.erase(std::unique(alpha.begin(),alpha.end(),[](Price a1, Price a2) {
        return !less(a1,a2) && !less(a2,a1);
    }),alpha.end());
    return alpha;
}

static void probe_forest(const Array& a, u32 base, u32 m, Count& count) {
    for (bool rev : {false,true}) {
        SplitForest forest(a,base,m,rev);
        auto val = [&](u32 i) { return rev ? a.f[base+m]-a.f[base+m-i] :
                                            a.f[base+i]-a.f[base]; };
        for (u32 l = 0; l < m; ++l)
            for (u32 r = l+1; r <= m; ++r) {
                u32 k = forest.argmin(l,r);
                if (k <= l || r < k) die("forest returned invalid endpoint");
                for (u32 e = l+1; e <= r; ++e)
                    if (wide(val(e)-val(l))*(k-l) < wide(val(k)-val(l))*(e-l))
                        die("forest skipped a lower slope");
                ++count.minima;
            }
    }
    auto want = a.catalogs(base,m)[U], got = sakai_catalog(a,base,m);
    if (got.size() != want.size() || !std::equal(got.begin(),got.end(),want.begin(),spans))
        die("Sakai and Cartesian envelopes differ");
    ++count.catalogs;
}

template<class T> static void test_queries(const vector<i32>& a, const T& expected,
                                           Count& count, u32 requested, bool all) {
    Tight tight(a,requested);
    Jk linear(a,CatalogBuild::linear,requested), sakai(a,CatalogBuild::sakai,requested);
    omss::Index packed(a,requested);
    auto check = [&](u32 l, u32 r, Price x) {
        auto z = expected(l,r,x);
        if (!same(linear.query(l,r,x),z) || !same(sakai.query(l,r,x),z) ||
            !same(tight.query(l,r,x),z) || !same(packed.query(l,r,x),z) ||
            !same(scan(a,l,r,x),z)) die("range answer differed");
        ++count.queries;
        if (x.num > 0) ++count.positive;
        else if (x.num == 0) ++count.zero;
        else ++count.negative;
        if (x.num == INT64_MIN || x.num == INT64_MAX) ++count.signed_extreme;
    };
    if (all) {
        for (u32 l = 0; l < a.size(); ++l)
            for (u32 r = l+1; r <= a.size(); ++r)
                for (auto x : points(a,l,r)) check(l,r,x);
        // Canonical c=1 can bypass the anchored reads in query(). Check
        // both sides of their switch prices in the actual internal summaries.
        for (u32 v = 1; v < 2*linear.cap/linear.block; ++v) {
            u32 m = linear.cap >> (width(v)-1), l = v*m-linear.cap;
            if (l+m > a.size()) continue;
            for (auto x : points(a,l,l+m)) {
                auto z = anchored_oracle(a,l,l+m,x);
                if (!summaries(linear.at_node(v,x),z) || !summaries(sakai.at_node(v,x),z))
                    die("SBST canonical summary differed");
                ++count.summaries;
            }
        }
    } else {
        std::mt19937_64 rng(20261222);
        u32 n = u32(a.size());
        for (u32 i = 0; i < 80; ++i) {
            u32 l = i % 4 == 0 ? 0 : u32(rng()%n);
            u32 r = i % 4 == 0 ? n : l+1+u32(rng()%(n-l));
            for (auto x : stress) check(l,r,x);
        }
    }
}

// Long-range oracle: independent recurrence on adjusted entries. No
// prefix table, rank/select, catalog, or summary from the indexes.
static Answer kadane(const vector<i32>& a,u32 l,u32 r,Price x) {
    wide total = 0;
    u32 start = l;
    Answer best{0,l,l};
    for (u32 k = l; k < r; ++k) {
        if (total <= 0) { start = k; total = 0; }
        total += wide(a[k])*x.den-x.num;
        if (best.i == best.j || total > best.score ||
            (total == best.score && k+1-start < best.j-best.i))
            best = {total,start,k+1};
    }
    return best;
}

int main(int argc, char** argv) {
    const bool full = argc == 2 && std::string(argv[1]) == "--full";
    if (argc != 1 && !full) return EXIT_FAILURE;
    Count count;
    { // Jo–Köppl arXiv v1 Figure 2: original uneven tree and equality.
        const vector<i32> a{4,1,6,1,8,0};
        const Array prefix(a,1);
        const std::array<std::array<u32,4>,5> expected{{
            {{0,6,7,2}}, {{0,3,5,2}}, {{0,2,4,1}}, {{3,6,8,1}}, {{3,5,1,1}}
        }};
        for (auto z : expected) {
            auto [l,r,num,den] = z;
            u32 half = (r-l)/2;
            Price shown{i64(num),den};
            auto actual = breakpoint(prefix,edge(prefix,l,r-l,true),half);
            if (less(shown,actual) || less(actual,shown)) die("Figure 2 switch");
            auto before = anchored_oracle(a,l,r,{i64(num)*67-1,den*67});
            auto at = anchored_oracle(a,l,r,shown);
            if (before[S].len() <= half || at[S].len() > half) die("suffix branch at equality");
        }
        test_queries(a,[&](u32 l,u32 r,Price x) { return oracle(a,l,r,x); },count,1,true);
    }
    u32 variants = 1;
    for (u32 n = 1; n <= (full ? 7U : 5U); ++n) {
        variants *= 3;
        for (u32 i = 0; i < variants; ++i) {
            vector<i32> a(n);
            u32 x = i;
            for (auto& v : a) { v = i32(x%3)-1; x /= 3; }
            Array t(a,1);
            // Probe every complete hull tree, including zero padding.
            for (u32 v = 1; v < 2*t.cap; ++v) {
                u32 m = t.cap >> (width(v)-1);
                probe_forest(t,v*m-t.cap,m,count);
            }
            test_queries(a,[&](u32 l,u32 r,Price q) { return oracle(a,l,r,q); },
                         count,1,true);
        }
    }
    std::mt19937_64 rng(20261221);
    for (u32 n : {17U,33U,65U,513U,4097U,65539U}) {
        if (n > (full ? 65539U : 513U)) break;
        for (u32 mode = 0; mode < (full ? 5U : 2U); ++mode) {
            vector<i32> a(n);
            for (u32 j = 0; j < n; ++j) {
                a[j] = mode == 0 ? (j%2 ? INT32_MIN : INT32_MAX) :
                       mode == 1 ? i32(j/3)-i32(n/6) :
                       mode == 2 ? i32(i64(rng()>>32)+INT32_MIN) :
                       mode == 3 ? 0 : i32((n-j)%33)-4;
            }
            for (u32 block : {0U,1U}) {
                if (block == 1 && n > 4097) continue;
                test_queries(a,[&](u32 l,u32 r,Price q) { return kadane(a,l,r,q); },
                             count,block,false);
            }
        }
    }
    std::cout << "PASS lower-hull minima=" << count.minima
              << " catalogs=" << count.catalogs << " summaries=" << count.summaries
              << " queries=" << count.queries << " positive=" << count.positive
              << " zero=" << count.zero << " negative=" << count.negative
              << " extreme=" << count.signed_extreme << '\n';
}
