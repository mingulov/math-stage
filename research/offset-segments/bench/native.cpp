// Fair uncompressed baseline and native benchmark driver (Linux x86-64).
// SPDX-License-Identifier: Apache-2.0
#include "../range/index.hpp"

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <sys/resource.h>

using namespace omss;
using namespace omss::detail;
using Clock = std::chrono::steady_clock;
using Words = std::array<u64, 3>;

// Same linear per-node construction, same prefix sums and fringe cutoff.
// Keep only one u32 per P/S and two per U, not explicit real keys. Each
// covered node gets three binary searches. O(n log n) words in the worst
// case; small local envelopes can be more economical than the packed index.
class Explicit : Array {
    vector<std::array<u32, 5>> offsets;
    Positions values;

    Summary visit(u32 v, u32 start, u32 m, u32 l, u32 r, Price x) const {
        if (l == start && r == start+m) {
            Summary answer;
            const auto& at = offsets[v];
            for (u32 s : {P, S, U}) {
                if (s == U && at[4] != U) { answer[U] = answer[at[4]]; break; }
                auto record = [&](u32 k) -> Span {
                    u32 a = at[s];
                    if (s == P) return {l, l + values[a+k]};
                    if (s == S) return {r - values[a+k], r};
                    return {values[a+2*k], values[a+2*k+1]};
                };
                u32 lo = 0, hi = (at[s+1]-at[s]) / (s == U ? 2 : 1);
                while (lo + 1 < hi) {
                    u32 mid = (lo + hi) / 2;
                    if (less(x, cross(record(mid-1), record(mid)))) hi = mid;
                    else lo = mid;
                }
                answer[s] = record(lo);
            }
            return answer;
        }
        if (m == block) return fringe(l, r, x);
        u32 mid = start + m/2;
        if (r <= mid) return visit(2*v, start, m/2, l, r, x);
        if (l >= mid) return visit(2*v+1, mid, m/2, l, r, x);
        auto a = visit(2*v, start, m/2, l, mid, x);
        auto b = visit(2*v+1, mid, m/2, mid, r, x);
        return join(a, b, x);
    }

public:
    explicit Explicit(const vector<i32>& a) : Array(a, 0), offsets(2*(cap/block)) {
        for (u32 v = 1; v < offsets.size(); ++v) {
            u32 m = cap >> (width(v)-1);
            auto cat = catalogs(v*m-cap, m);
            offsets[v][4] = alias(cat);
            for (u32 s : {P, S, U}) {
                offsets[v][s] = u32(values.size());
                if (s == U && offsets[v][4] != U) break;
                for (Span z : cat[s]) {
                    if (s == U) { values.push_back(z.i); values.push_back(z.j); }
                    else values.push_back(z.len());
                }
            }
            offsets[v][3] = u32(values.size());
        }
        values.shrink_to_fit();
    }

    Answer query(u32 l, u32 r, Price x) const {
        auto z = visit(1, 0, cap, l, r, x)[U];
        return {score(z, x), z.i, z.j};
    }

    Index::Bytes bytes() const {
        return {sizeof(*this), f.capacity()*sizeof(f[0]), offsets.capacity()*sizeof(offsets[0]),
                0, values.capacity()*sizeof(values[0])};
    }
};

struct Query { u32 l, r; Price x; };

static Answer scan(const vector<i32>& a, const Query& q) {
    wide total = 0, smallest = 0;
    u32 start = q.l;
    Answer best{};
    for (u32 i = q.l; i < q.r; ++i) {
        total += wide(a[i])*q.x.den - q.x.num;
        wide value = total - smallest;
        if (i == q.l || value > best.score ||
            (value == best.score && i+1-start < best.j-best.i))
            best = {value, start, i+1};
        if (total <= smallest) { smallest = total; start = i+1; }
    }
    return best;
}

static Words pack(Answer z) {
    __uint128_t raw = __uint128_t(z.score);
    return {u64(raw), u64(raw >> 64), u64(z.i) | (u64(z.j) << 32)};
}

static vector<i32> make_data(const std::string& kind, u32 n) {
    std::mt19937_64 rng(20261215);
    vector<i32> a(n);
    for (u32 i = 0; i < n; ++i) {
        if (kind == "increasing") a[i] = i32(i);
        else if (kind == "notched") a[i] = i32(i) - (i%32 == 31 ? 3 : 0);
        else if (kind == "tent") a[i] = i32(std::min(i, n-1-i));
        else if (kind == "saw") a[i] = i32(i%4096);
        else if (kind == "flat") a[i] = 0;
        else if (kind == "random") a[i] = i32(i64(rng() >> 32) + INT32_MIN);
        else throw std::invalid_argument("workload");
    }
    return a;
}

static vector<Query> make_queries(const vector<i32>& a, u32 q) {
    std::mt19937_64 rng(20261216);
    u32 n = u32(a.size());
    vector<Query> queries(q);
    for (u32 t = 0; t < q; ++t) {
        u32 l = u32(rng()%n), r = u32(rng()%n);
        if (l > r) std::swap(l, r);
        Price x{3*i64(a[rng()%n]) + i32(t%3) - 1, 3};
        queries[t] = {l, r+1, x};
    }
    return queries;
}

static long peak_kib() {
    struct rusage ru{};
    if (getrusage(RUSAGE_SELF, &ru)) throw std::runtime_error("getrusage");
    return ru.ru_maxrss;
}

template<class T>
static void run(const vector<i32>& a, const vector<Query>& queries) {
    auto t0 = Clock::now();
    T index(a);
    auto t1 = Clock::now();
    long peak = peak_kib();
    vector<Words> answers(queries.size());
    auto t2 = Clock::now();
    for (u32 i = 0; i < queries.size(); ++i) {
        auto q = queries[i];
        answers[i] = pack(index.query(q.l, q.r, q.x));
    }
    auto t3 = Clock::now();
    // Independent prefix-minimum scans outside the timed section.
    u32 checked = std::min(u32(queries.size()), 16U);
    for (u32 i = 0; i < checked; ++i) {
        if (pack(scan(a, queries[i])) != answers[i])
            throw std::logic_error("scan mismatch");
    }
    auto b = index.bytes();
    using std::chrono::duration_cast;
    using std::chrono::nanoseconds;
    std::cerr << duration_cast<nanoseconds>(t1-t0).count() << ' '
              << duration_cast<nanoseconds>(t3-t2).count() << ' '
              << peak << ' ' << b.object << ' ' << b.prefix << ' ' << b.nodes << ' '
              << b.directories << ' ' << b.pool << ' ' << checked << '\n';
    if (std::fwrite(answers.data(), sizeof(Words), answers.size(), stdout) != answers.size())
        throw std::runtime_error("output");
}

int main(int argc, char** argv) {
    static_assert(sizeof(Words) == 24);
    if (argc != 5) return 2;
    auto n = std::stoul(argv[3]), q = std::stoul(argv[4]);
    if (n == 0 || n > Index::max_size || q == 0 || q > (1U << 20)) return 2;
    auto data = make_data(argv[2], u32(n));
    auto queries = make_queries(data, u32(q));
    std::string impl = argv[1];
    if (impl == "packed") run<Index>(data, queries);
    else if (impl == "explicit") run<Explicit>(data, queries);
    else return 2;
}
