// SPDX-License-Identifier: Apache-2.0
#include "../range/chronological.hpp"
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
using omss::Answer;using omss::Price;
using u32=std::uint32_t;using i64=std::int64_t;using wide=__int128;
using New=omss::chronological::Index;using Work=omss::chronological::Work;
bool same(Answer a,Answer b){return a.i==b.i && a.j==b.j && a.score==b.score;}
Answer oracle(const std::vector<std::int32_t>&x,u32 l,u32 r,Price p){
    Answer best{0,0,0};
    for(u32 a=l;a<r;++a){wide sum=0;for(u32 b=a+1;b<=r;++b){
        sum+=wide(x[b-1])*p.den-p.num;
        if(!best.j || sum>best.score || (sum==best.score && (b-a<best.j-best.i || (b-a==best.j-best.i && a<best.i))))
            best={sum,a,b};
    }}return best;
}
std::uint64_t cases=0,rows=0;
void run(const std::vector<std::int32_t>& x,bool full) {
    u32 n=u32(x.size());New idx(x);omss::Index old(x);
    auto check=[&](u32 l,u32 r,Price p) {
        Work work;auto a=idx.query(l,r,p,&work),b=old.query(l,r,p);
        if(!same(a,b) || ((full || r-l<=35) && !same(oracle(x,l,r,p),a))){
            std::cerr<<"n/l/r/p "<<n<<"/"<<l<<"/"<<r<<"/"<<p.num<<"/"<<p.den<<" got "<<a.i<<","<<a.j<<" expected "<<b.i<<","<<b.j<<"\n";
            std::abort();
        }
        assert(work.visits<=300*(1+omss::detail::width(n)));++cases;
    };
    if(full){
        for(u32 l=0;l<n;++l)for(u32 r=l+1;r<=n;++r){
            std::set<Price,decltype(&omss::detail::less)> points(&omss::detail::less);
            points.insert({-25,1});points.insert({25,1});points.insert({0,1});
            std::vector<std::pair<u32,i64>> lines{{0,0}};
            for(u32 a=l;a<r;++a){i64 s=0;for(u32 b=a+1;b<=r;++b){s+=x[b-1];lines.emplace_back(b-a,s);}}
            for(auto [i,u]:lines)for(auto [j,v]:lines)if(i<j)points.insert({v-u,j-i});
            bool have=false;Price prev{};
            for(auto p:points){check(l,r,p);if(have)check(l,r,{prev.num*p.den+p.num*prev.den,2*prev.den*p.den});prev=p;have=true;}
        }
    }else{
        std::mt19937 rand(n+199);auto pick=[&](u32 m){return std::uniform_int_distribution<u32>(0,m-1)(rand);};
        for(u32 j=0;j<600;++j){
            u32 l=pick(n),r=l+1+pick(n-l);Price p{int(pick(303))-151,1+pick(41)};
            if(j%4==0)p={x[l],1};
            if(j%4==1)p={j%8==1?INT64_MAX:INT64_MIN,UINT32_MAX};
            check(l,r,p);
        }
    }
    for(auto s:idx.counters()){assert(s.collisions<=s.alloc_cells);assert(s.augmented<=2*s.keys);}
    ++rows;
}
int main(){
    for(u32 n=1;n<=6;++n){u32 count=1;for(u32 i=0;i<n;++i)count*=3;
        for(u32 k=0;k<count;++k){u32 q=k;std::vector<std::int32_t>x(n);for(auto& v:x){v=int(q%3)-1;q/=3;}run(x,true);}
    }
    for(u32 n:{31,32,33,127,128,129,513,2049}){
        std::vector<std::int32_t> x(n);std::mt19937 rnd(n);
        for(unsigned mode=0;mode<7;++mode){
            for(u32 j=0;j<n;++j)x[j]=mode==0?0:mode==1?int(j):mode==2?-int(j):mode==3?(j%2?INT32_MIN:INT32_MAX):
                mode==4?int(rnd()%9)-4:mode==5?int((j%13)*(j%13)):int(rnd()%200003)-100001;
            run(x,false);
        }
    }
    std::cout<<"PASS arrays="<<rows<<" canonical windows="<<cases<<'\n';
}
