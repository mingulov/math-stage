// Independent exact checks for the native range index.
// SPDX-License-Identifier: Apache-2.0
#include "../range/index.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using namespace omss;
using std::vector;
using u32 = std::uint32_t;
using i32 = std::int32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;
using i128 = __int128;

static constexpr u64 seed = 20261215;
static std::mt19937_64 rng(seed);
static u64 vectors, arrays, ranges, queries;
static Audit audit;

static void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// Boundary and sparse exceptions must work even when surrounded by garbage.
static void primitive_tests() {
    using namespace omss::detail;
    Pool p;
    std::vector<u32> lengths{0, 1, 2, 15, 16, 63, 64, 65, 127, 128, 255,
                             256, 257, 513, 8191, 32768, 65537, 131111};
    for (u32 n : lengths) {
        for (u32 mode = 0; mode < 9; ++mode) {
            vector<u32> ones;
            for (u32 i = 0; i < n; ++i) {
                bool on = false;
                switch (mode) {
                    case 0: break;
                    case 1: on = true; break;
                    case 2: on = i % 4 == 0; break;
                    case 3: on = i % 5 == 0; break;
                    case 4: on = i % 511 == 0; break;
                    case 5: on = i < 120 || i >= 33000; break;
                    case 6: on = i < 5 || i + 2 >= n; break;
                    case 7: on = rng() % 3 == 0; break;
                    default: on = rng() % 100 == 1;
                }
                if (on) ones.push_back(i);
            }
            Rank r(p, n, ones);
            Select s(p, n, ones);
            p.words.push_back(~u64{});
            u32 seen = 0;
            for (u32 i = 0; i <= n; ++i) {
                check(r.rank(p, i) == seen, "rank");
                if (i == n) break;
                bool one = seen < ones.size() && ones[seen] == i;
                check(r.test(p, i) == one, "test");
                if (one) check(s.at(p, seen++) == i, "select");
            }
            ++vectors;
        }
    }
    for (u32 width = 0; width <= 64; ++width) {
        for (u32 phase = 0; phase < 64; ++phase) {
            u32 begin = p.allocate(2);
            u64 data = rng() & mask(width);
            p.put(begin, phase, width, data);
            check(p.get(begin, phase, width) == data, "unaligned data");
            check(!p.get(begin, 0, phase), "left spill");
            check(!p.get(begin, phase + width, 64 - width), "right spill");
        }
    }
}

using Order = std::tuple<i128, i32, i32>;  // higher scaled score, shorter, earlier

// Independent O(length) scan of the original entries, not the prefix array.
static Order scan(const vector<i32>& a, u32 l, u32 r, Price price) {
    Order answer;
    i128 run = 0;
    u32 start = l;
    for (u32 i = l; i < r; ++i) {
        if (run <= 0) {
            run = 0;
            start = i;
        }
        run += i128(a[i]) * price.den - price.num;
        Order current{run, i32(start) - i32(i + 1), -i32(start)};
        if (i == l || answer < current) answer = current;
    }
    return answer;
}

static void probe(const Index& index, u32 l, u32 r, Price x, Order want) {
    QueryStats stats{};
    Answer answer = index.query(l, r, x, &stats);
    if (answer.score != std::get<0>(want) || answer.i != u32(-std::get<2>(want))
        || answer.j - answer.i != u32(-std::get<1>(want))) {
        std::cerr << "Range [" << l << ',' << r << "), price " << x.num << '/'
                  << x.den << ", returned [" << answer.i << ',' << answer.j
                  << "), expected start " << -std::get<2>(want) << " length "
                  << -std::get<1>(want) << "\n";
        throw std::runtime_error("answer");
    }
    check(stats.root <= index.height() + 3, "root probes");
    check(stats.visits && stats.visits <= 4 * index.height() + 1, "visits");
    check(stats.bridge <= 2 * (stats.visits - 1), "bridge probes");
    check(stats.fringe <= 2 * (index.block() - 1), "scanned fringe");
    ++queries;
}

struct Line { i64 sum; u32 start, len; };

static void exhaustive(const vector<i32>& a) {
    ++arrays;
    Index full(a, 1, &audit), compact(a, 0, &audit);
    for (u32 l = 0; l < a.size(); ++l) {
        for (u32 r = l + 1; r <= a.size(); ++r) {
            ++ranges;
            vector<Line> lines;
            for (u32 i = l; i < r; ++i) {
                i64 sum = 0;
                for (u32 j = i; j < r; ++j) {
                    sum += a[j];
                    lines.push_back({sum, i, j + 1 - i});
                }
            }
            // Every pairwise intersection plus one sample from every open
            // cell. The mediant is strictly interior; no floats are needed.
            vector<Price> keys{{0, 1}};
            for (auto u : lines)
                for (auto v : lines)
                    if (u.len > v.len) keys.push_back({u.sum - v.sum, u.len - v.len});
            auto before = [](Price u, Price v) { return u.num * v.den < v.num * u.den; };
            std::sort(keys.begin(), keys.end(), before);
            keys.erase(std::unique(keys.begin(), keys.end(), [](Price u, Price v) {
                return u.num * v.den == v.num * u.den;
            }), keys.end());
            auto test = [&](Price x) {
                auto order = [&](Line w) -> Order {
                    return {i128(w.sum)*x.den - i128(x.num)*w.len, -i32(w.len), -i32(w.start)};
                };
                auto best = order(lines[0]);
                for (auto w : lines) best = std::max(best, order(w));
                probe(full, l, r, x, best);
                probe(compact, l, r, x, best);
            };
            Price prev = keys.front();
            test({prev.num - prev.den, prev.den});
            for (auto x : keys) {
                if (before(prev, x)) test({x.num + prev.num, x.den + prev.den});
                test(x);
                prev = x;
            }
            test({prev.num + prev.den, prev.den});
        }
    }
}

static void sampled(u32 size, u32 mode, u32 count, u32 block = 0) {
    constexpr i32 hi = INT32_MAX, lo = INT32_MIN;
    vector<i32> a(size);
    for (u32 j = 0; j < size; ++j) {
        switch (mode) {
            case 0: a[j] = 0; break;
            case 1: a[j] = hi; break;
            case 2: a[j] = lo; break;
            case 3: a[j] = (j & 1) ? lo : hi; break;
            case 4: a[j] = hi - i32(j); break;
            case 5: a[j] = lo + i32(j); break;
            case 6: a[j] = i32(rng() % 3) - 1; break;
            case 7: a[j] = j % 511 ? i32(j % 511) : hi; break;
            case 8: a[j] = j % 97 ? hi - i32(j % 97) : lo; break;
            default: a[j] = i32(i64(rng() >> 32) + lo);
        }
    }
    ++arrays;
    Index index(a, block, &audit);
    for (u32 t = 0; t < count; ++t) {
        u32 l = u32(rng() % size), r = l + 1 + u32(rng() % (size - l));
        if (t % 4 == 0) { l = 0; r = size; }
        if (size > 2 && t % 4 == 1) { l = 1; r = size - 1; }
        i64 sum = 0;
        for (u32 j = l; j < r; ++j) sum += a[j];
        u32 m = r - l;
        const Price prices[] = {
            {sum, m}, {sum * 31 + 1, m * 31}, {sum * 31 - 1, m * 31},
            {a[l], 1}, {a[r-1], 1}, {0, 1}, {-1, 2},
            {INT64_MIN, 1}, {INT64_MAX, UINT32_MAX}, {INT64_MIN, UINT32_MAX},
            {i64(hi) * UINT32_MAX - 1, UINT32_MAX},
            {i64(lo) * UINT32_MAX + 1, UINT32_MAX},
            {i64(rng() >> 1), u32(rng()) | 1U}
        };
        ++ranges;
        for (auto x : prices) probe(index, l, r, x, scan(a, l, r, x));
    }
}

template<class F>
static void invalid(F fn) {
    try { fn(); }
    catch (const std::invalid_argument&) { return; }
    throw std::runtime_error("invalid input accepted");
}

int main(int argc, char** argv) {
    bool full = argc == 2 && std::string(argv[1]) == "--full";
    if (argc != 1 && !full) return 2;
    primitive_tests();
    invalid([] { Index index({}); });
    invalid([] { Index index({1, 2, 3}, 3); });
    invalid([] { Index index({1, 2, 3}, 4); });
    invalid([] { Index index(vector<i32>(Index::max_size + 1)); });
    Index demo({4, -3, 1});
    Answer z = demo.query(0, 3, {1, 2});
    check(z.score == 7 && z.i == 0 && z.j == 1, "README example");
    invalid([&] { demo.query(0, 3, {0, 0}); });
    invalid([&] { demo.query(0, 4, {0, 1}); });
    invalid([&] { demo.query(0, 0, {0, 1}); });
    invalid([&] { demo.query(2, 1, {0, 1}); });
    u32 count = 1;
    for (u32 n = 1; n <= (full ? 7U : 5U); ++n) {
        count *= 3;
        for (u32 code = 0; code < count; ++code) {
            u32 v = code;
            vector<i32> a(n);
            for (auto& x : a) { x = i32(v % 3) - 1; v /= 3; }
            exhaustive(a);
        }
    }
    // These 16 entries force deep (>2 hops and below the explicit
    // directory) referrals with an untrimmed tree.
    exhaustive({12, 11, 7, 7, 4, 7, 2, 12, 12, 9, 5, 8, 3, 7, 4, 9});
    for (u32 h = 2; h <= (full ? 14U : 10U); ++h)
        for (u32 n : {(1U << h) - 1, 1U << h, (1U << h) + 1})
            for (u32 mode = 0; mode < 10; ++mode)
                sampled(n, mode, full ? 24 : 10);
    // Random untrimmed and intermediate cutoffs exercise short subtrees.
    for (u32 b : {1U, 2U, 4U, 8U})
        for (u32 rep = 0; rep < (full ? 50U : 3U); ++rep)
            sampled(513 + u32(rng() % 1536), 9, 8, b);
    check(audit.masks == 254, "missing a reachable three-bit transition mask");
    check(audit.near && audit.deep && audit.shallow && audit.bridges && audit.intervals && audit.tails,
          "test did not exercise the cascade");
    std::cout << "PASS seed=" << seed << " vectors=" << vectors
              << " arrays=" << arrays << " ranges=" << ranges
              << " queries=" << queries << " intervals=" << audit.intervals
              << " keys=" << audit.keys << " near=" << audit.near << " shallow=" << audit.shallow
              << " deep=" << audit.deep << " bridges=" << audit.bridges
              << " tails=" << audit.tails << " masks=" << audit.masks << "\n";
}
