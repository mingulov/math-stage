// SPDX-License-Identifier: Apache-2.0
#include "../range/peel_geometry.hpp"
#include <cassert>
#include <iostream>
#include <random>
using G=omss::peel::Geometry;
using u32=G::u32;
using wide=G::wide;
std::uint64_t extrema=0,cuts=0;
void run(const std::vector<std::int32_t>& x,bool full) {
    std::vector<std::int64_t> y{0};
    for(auto v:x) y.push_back(y.back()+v);
    G g(x);
    u32 n=static_cast<u32>(x.size());
    std::mt19937 rng(n);
    auto ext=[&](u32 l,u32 r,omss::Price p) {
        for(bool high:{false,true}) for(bool late:{false,true}) {
            u32 best=l;
            auto h=[&](u32 j){return wide(y[j])*p.den-wide(j)*p.num;};
            for(u32 j=l+1;j<=r;++j) {
                if((high?h(j)>h(best):h(j)<h(best)) || (late && h(j)==h(best))) best=j;
            }
            assert(g.extreme(l,r,p,high,late)==best); ++extrema;
        }
    };
    auto cut=[&](u32 a,u32 b,u32 l,u32 r) {
        const auto c=g.cut(a,b,l,r);
        assert(l<=c.at && c.at<=r);
        auto val=[&](u32 i,u32 j){return wide(y[j]-y[i])*c.slope.den-wide(j-i)*c.slope.num;};
        assert((c.suffix?val(c.at,b):val(a,c.at))==0);
        for(u32 t=l;t<=r;++t) assert(val(a,t)>=0 && val(t,b)>=0);
        ++cuts;
    };
    if(full) {
        for(u32 l=0;l<=n;++l) for(u32 r=l;r<=n;++r) {
            for(int p=-5;p<=5;++p) ext(l,r,{p,2});
            for(u32 a=0;a<l;++a) for(u32 b=r+1;b<=n;++b) cut(a,b,l,r);
        }
    } else for(unsigned k=0;k<700;++k) {
        auto pick=[&](u32 lim){return std::uniform_int_distribution<u32>(0,lim-1)(rng);};
        u32 a=pick(n-1),b=a+2+pick(n-a-1),l=a+1+pick(b-a-1),r=l+pick(b-l);
        cut(a,b,l,r);
        ext(a,b,{y[b]-y[a],b-a}); // exact chord ties
        ext(l,r,{k%2?INT64_MAX:INT64_MIN,UINT32_MAX});
    }
}
int main() {
    for(unsigned n=1;n<=6;++n) {
        unsigned count=1; for(unsigned i=0;i<n;++i) count*=3;
        for(unsigned j=0;j<count;++j) {
            unsigned k=j; std::vector<std::int32_t> row(n);
            for(auto& x:row){x=static_cast<int>(k%3)-1;k/=3;} run(row,true);
        }
    }
    for(u32 n:{31,32,33,255,256,257,1025}) {
        std::vector<std::int32_t> row(n);
        for(unsigned mode=0;mode<5;++mode) {
            for(u32 i=0;i<n;++i) row[i]=mode==0?0:mode==1?static_cast<int>(i):
                mode==2?-static_cast<int>(i):mode==3?(i%2?INT32_MIN:INT32_MAX):
                static_cast<int>((73*i+31)%97)-49;
            run(row,false);
        }
    }
    std::cout<<"PASS extrema="<<extrema<<" cut certificates="<<cuts<<'\n';
}
