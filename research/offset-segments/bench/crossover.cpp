// Linux x86-64 independent-process driver for the R-OMSS comparison.
// SPDX-License-Identifier: Apache-2.0
#include "range_baselines.hpp"

#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <random>
#include <string>

namespace {
using namespace comparison;
using Clock = std::chrono::steady_clock;
using WordTriple = std::array<u64,3>;
static_assert(sizeof(WordTriple) == 24);
struct Query { u32 l, r; Price x; };

u64 ns(Clock::duration d) {
    return u64(std::chrono::duration_cast<std::chrono::nanoseconds>(d).count());
}

WordTriple encode(Answer z) {
    __uint128_t s = __uint128_t(z.score);
    return {u64(s),u64(s>>64),u64(z.i)|(u64(z.j)<<32)};
}

vector<i32> data(const std::string& kind,u32 n) {
    std::mt19937_64 rng(20261215);
    vector<i32> a(n);
    for (u32 i = 0; i < n; ++i) {
        if (kind == "increasing") a[i] = i32(i);
        else if (kind == "notched") a[i] = i32(i)-(i%32 == 31 ? 3 : 0);
        else if (kind == "tent") a[i] = i32(std::min(i,n-1-i));
        else if (kind == "saw") a[i] = i32(i%4096);
        else if (kind == "flat") a[i] = 0;
        else if (kind == "random") a[i] = i32(i64(rng()>>32)+INT32_MIN);
        else throw std::invalid_argument("data family");
    }
    return a;
}

vector<Query> batch(const vector<i32>& a,const std::string& mode,u32 count) {
    std::mt19937_64 rng(20261216);
    u32 n = u32(a.size());
    vector<Query> queries(count);
    for (u32 t = 0; t < count; ++t) {
        u32 u = u32(rng()%n), v = u32(rng()%n);
        u32 l = std::min(u,v), r = std::max(u,v)+1;
        i64 num = 3*i64(a[rng()%n])+i32(t%3)-1;
        if (mode == "positive") { if (num <= 0) num = 1-num; }
        else if (mode == "zero") num = 0;
        else if (mode == "short" || mode == "local") {
            u32 lo = mode == "short" ? 1 : std::min(n,64U);
            u32 hi = mode == "short" ? std::min(n,8U) : std::min(n,512U);
            u32 len = lo+v%(hi-lo+1);
            l = u%(n-len+1);
            r = l+len;
        } else if (mode == "full") { l = 0; r = n; }
        else if (mode == "nearfull") { l = n >= 3 ? 1 : 0; r = n >= 3 ? n-1 : n; }
        else if (mode != "mixed" && mode != "small") throw std::invalid_argument("query mode");
        queries[t] = {l,r,{num,3}};
    }
    return queries;
}

std::pair<u64,u64> rss() {
    // VmHWM describes this executable, rather than a high-water mark
    // inherited from Python before exec. The numbers are Linux KiB.
    std::ifstream in("/proc/self/status");
    u64 peak = 0, resident = 0;
    for (std::string line; std::getline(in,line);) {
        if (line.compare(0,6,"VmHWM:") == 0) peak = std::stoull(line.substr(6));
        if (line.compare(0,6,"VmRSS:") == 0) resident = std::stoull(line.substr(6));
    }
    if (!peak || !resident) throw std::runtime_error("RSS counters");
    return {peak,resident};
}

struct BareScan {
    const vector<i32>& a;
    explicit BareScan(const vector<i32>& data) : a(data) {}
    Answer query(u32 l,u32 r,Price x) const { return scan(a,l,r,x); }
    Index::Bytes bytes() const { return {sizeof(*this),a.capacity()*sizeof(a[0]),0,0,0}; }
};

const std::array<std::string,8> modes{"mixed","positive","zero","short","local","full","nearfull","small"};

template<class T,class... Args>
void run(const vector<i32>& a,u32 q,u32 rotation,bool reverse,Args... args) {
    constexpr bool scanning = std::is_same_v<T,BareScan>;
    auto before = rss();
    auto t0 = Clock::now();
    T index(a,args...);
    auto t1 = Clock::now();
    auto after = rss();
    auto b = index.bytes();
    u64 counts[3] = {0,0,0};
    if constexpr (std::is_same_v<T,Tight>) counts[0] = index.local_records;
    if constexpr (std::is_same_v<T,Tight> || std::is_same_v<T,Jk>) {
        counts[1] = index.unrestricted_records;
        counts[2] = index.root_records;
    }
    std::cerr << "build " << ns(t1-t0) << ' ' << before.first << ' ' << after.first << ' '
              << after.second << ' ' << b.object << ' ' << b.prefix << ' ' << b.nodes << ' '
              << b.directories << ' ' << b.pool << ' ' << counts[0] << ' ' << counts[1]
              << ' ' << counts[2] << '\n';
    for (u32 i = 0; i < modes.size(); ++i) {
        auto& m = modes[(rotation+(reverse ? u32(modes.size())-1-i : i))%modes.size()];
        u32 count = (m == "small") ? std::min(q,1024U) : q;
        // Full/mixed scans use a published prefix of the same batch.
        u32 k = (m == "short" || m == "local") ? count : std::min(count,128U);
        auto queries = batch(a,m,scanning ? k : count);
        vector<WordTriple> answers(queries.size());
        auto t2 = Clock::now();
        for (u32 j = 0; j < queries.size(); ++j) {
            auto z = queries[j];
            answers[j] = encode(index.query(z.l,z.r,z.x));
        }
        auto t3 = Clock::now();
        if constexpr (!scanning) {
            // Different algorithm, untimed; all outputs also byte-compared
            // across indexed methods and with the timed scan prefix.
            auto test = [&](u32 j) {
                auto z = queries[j];
                if (encode(scan(a,z.l,z.r,z.x)) != answers[j])
                    throw std::logic_error("scan mismatch");
            };
            for (u32 j = 0; j < std::min(count,4U); ++j) test(j);
            for (u32 j = 0; j < std::min(count,4U); ++j) test(count-1-j);
        }
        u32 lo = u32(a.size()), hi = 1, positive = 0, zero = 0;
        u64 lengths = 0;
        for (auto z : queries) {
            lo = std::min(lo,z.r-z.l);
            hi = std::max(hi,z.r-z.l);
            lengths += z.r-z.l;
            positive += z.x.num > 0;
            zero += z.x.num == 0;
        }
        std::cerr << m << ' ' << answers.size() << ' ' << ns(t3-t2) << ' ' << lo
                  << ' ' << hi << ' ' << lengths << ' ' << positive << ' ' << zero << '\n';
        if (std::fwrite(answers.data(),sizeof(WordTriple),answers.size(),stdout) != answers.size())
            throw std::runtime_error("answer output");
    }
}
}  // namespace

int main(int argc,char** argv) {
    try {
        if (argc != 7) throw std::invalid_argument("method family n q rotation reverse");
        auto n = std::stoul(argv[3]), q = std::stoul(argv[4]);
        auto order = std::stoul(argv[5]), reverse = std::stoul(argv[6]);
        if (!n || n > Index::max_size || !q || q > (1U<<18) || order >= modes.size() || reverse > 1)
            throw std::invalid_argument("benchmark limit");
        auto a = data(argv[2],u32(n));
        std::string name = argv[1];
        if (name == "packed") run<Index>(a,u32(q),u32(order),bool(reverse));
        else if (name == "tight") run<Tight>(a,u32(q),u32(order),bool(reverse));
        else if (name == "jk_linear") run<Jk>(a,u32(q),u32(order),bool(reverse),CatalogBuild::linear);
        else if (name == "jk_sakai") run<Jk>(a,u32(q),u32(order),bool(reverse),CatalogBuild::sakai);
        else if (name == "scan") run<BareScan>(a,u32(q),u32(order),bool(reverse));
        else throw std::invalid_argument("benchmark method");
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << '\n';
        return 2;
    }
}
