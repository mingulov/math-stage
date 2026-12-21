// Matched native timing driver for the opt-in guarded index.
// SPDX-License-Identifier: Apache-2.0
#include "../range/hybrid.hpp"
#include "range_baselines.hpp"

#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <random>
#include <string>

namespace {
using namespace comparison;
using namespace omss::experiment;
using Clock = std::chrono::steady_clock;
using Bits = std::array<u64,3>;
static_assert(sizeof(Bits)==24);

struct Query { u32 l,r; Price x; };
const std::array<std::string,8> profiles{"mixed","positive","zero","short","local","full","nearfull","small"};

u64 nanos(Clock::duration d) {
    return u64(std::chrono::duration_cast<std::chrono::nanoseconds>(d).count());
}

Bits encode(Answer z) {
    __uint128_t s = __uint128_t(z.score);
    return {u64(s),u64(s>>64),u64(z.i)|(u64(z.j)<<32)};
}

vector<i32> make_data(const std::string& kind,u32 n) {
    std::mt19937_64 rng(kind=="shifted" ? 20261237 : 20261215);
    vector<i32> a(n);
    for (u32 j = 0; j < n; ++j) {
        if (kind=="increasing") a[j]=i32(j);
        else if (kind=="notched") a[j]=i32(j)-(j%32==31 ? 3 : 0);
        else if (kind=="tent") a[j]=i32(std::min(j,n-1-j));
        else if (kind=="saw") a[j]=i32(j%4096);
        else if (kind=="flat") a[j]=0;
        else if (kind=="random" || kind=="shifted") a[j]=i32(i64(rng()>>32)+INT32_MIN);
        else if (kind=="island") a[j]=(j>=n/4 && j<3*n/4) ? i32(j) : 0;
        else throw std::invalid_argument("data family");
    }
    return a;
}

// Same PR #3 seeds, draw order and profile transformations. A
// cross-archive digest check detects any accidental change.
vector<Query> batch(const vector<i32>& a,const std::string& mode,u32 count) {
    std::mt19937_64 rng(20261216);
    u32 n = u32(a.size());
    vector<Query> queries(count);
    for (u32 t = 0; t < count; ++t) {
        u32 u = u32(rng()%n), v = u32(rng()%n);
        u32 l = std::min(u,v), r = std::max(u,v)+1;
        i64 num = 3*i64(a[rng()%n])+i32(t%3)-1;
        if (mode=="positive") { if (num<=0) num=1-num; }
        else if (mode=="zero") num=0;
        else if (mode=="short" || mode=="local") {
            u32 lo = mode=="short" ? 1 : std::min(n,64U);
            u32 hi = mode=="short" ? std::min(n,8U) : std::min(n,512U);
            u32 len = lo+v%(hi-lo+1);
            l = u%(n-len+1); r = l+len;
        } else if (mode=="full") { l=0; r=n; }
        else if (mode=="nearfull") { l=n>=3 ? 1 : 0; r=n>=3 ? n-1 : n; }
        queries[t] = {l,r,{num,3}};
    }
    return queries;
}

std::pair<u64,u64> rss() {
    std::ifstream in("/proc/self/status");
    u64 peak = 0, resident = 0;
    for (std::string line; std::getline(in,line);) {
        if (line.compare(0,6,"VmHWM:")==0) peak=std::stoull(line.substr(6));
        if (line.compare(0,6,"VmRSS:")==0) resident=std::stoull(line.substr(6));
    }
    if (!peak || !resident) throw std::runtime_error("RSS counters");
    return {peak,resident};
}

template<class Make> void run(const vector<i32>& a,u32 q,u32 rotate,bool reverse,Make make) {
    auto before = rss();
    auto start = Clock::now();
    auto idx = make();
    auto built = Clock::now();
    auto after = rss();
    auto b = idx.bytes();
    BuildInfo budget;
    bool chosen = false;
    u32 samples = 0;
    if constexpr (std::is_same_v<decltype(idx),FastPacked>) samples = idx.samples();
    if constexpr (std::is_same_v<decltype(idx),HybridIndex>) {
        budget = idx.info(); chosen = idx.explicit_mode(); samples = idx.root_samples();
    }
    std::cerr << "build " << nanos(built-start) << ' ' << before.first << ' ' << after.first
              << ' ' << after.second << ' ' << b.object << ' ' << b.prefix << ' ' << b.nodes
              << ' ' << b.directories << ' ' << b.pool << ' ' << chosen << ' '
              << int(budget.reason) << ' ' << budget.words << ' ' << budget.probe_bound
              << ' ' << budget.catalog_items << ' ' << budget.pilot_items << ' ' << samples << '\n';
    for (u32 i = 0; i < profiles.size(); ++i) {
        const auto& m = profiles[(rotate+(reverse ? u32(profiles.size())-1-i : i))%profiles.size()];
        u32 count = m=="small" ? std::min(q,1024U) : q;
        auto work = batch(a,m,count);
        vector<Bits> answers(work.size());
        auto t0 = Clock::now();
        for (u32 j = 0; j < work.size(); ++j) {
            auto z = work[j];
            answers[j] = encode(idx.query(z.l,z.r,z.x));
        }
        auto t1 = Clock::now();
        auto check = [&](u32 j) {
            auto z = work[j];
            if (answers[j] != encode(comparison::scan(a,z.l,z.r,z.x)))
                throw std::logic_error("scan mismatch");
        };
        for (u32 k = 0; k < std::min(count,4U); ++k) { check(k); check(count-1-k); }
        std::cerr << m << ' ' << answers.size() << ' ' << nanos(t1-t0) << '\n';
        if (std::fwrite(answers.data(),sizeof(Bits),answers.size(),stdout)!=answers.size())
            throw std::runtime_error("answer output");
    }
}
}  // namespace

int main(int argc,char** argv) {
    try {
        if (argc!=7) throw std::invalid_argument("method family n q rotation reverse");
        auto n = std::stoul(argv[3]), q = std::stoul(argv[4]);
        auto order = std::stoul(argv[5]), reverse = std::stoul(argv[6]);
        if (!n || n>Index::max_size || !q || q>(1U<<18) || order>=profiles.size() || reverse>1)
            throw std::invalid_argument("benchmark limit");
        auto a = make_data(argv[2],u32(n));
        auto use = [&](auto make) { run(a,u32(q),u32(order),bool(reverse),make); };
        std::string name = argv[1];
        if (name=="packed") use([&] { return Index(a); });
        else if (name=="tight") use([&] { return Tight(a); });
        else if (name=="fast") use([&] { return FastPacked(a,0,false); });
        else if (name=="sampled") use([&] { return FastPacked(a,0,true); });
        else if (name=="hybrid") use([&] { return HybridIndex(a); });
        else throw std::invalid_argument("benchmark method");
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << '\n';
        return 2;
    }
}
