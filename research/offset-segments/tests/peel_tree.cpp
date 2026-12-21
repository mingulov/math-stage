// SPDX-License-Identifier: Apache-2.0
#include "../range/peel_tree.hpp"
#include <cassert>
#include <iostream>
#include <random>
using T=omss::peel::Tree;
using u32=std::uint32_t;
using wide=__int128;
std::uint64_t rows=0,checks=0,failures=0,splices=0;
void run(const std::vector<std::int32_t>& x) {
    std::vector<std::int64_t> y{0};
    for(auto h:x)y.push_back(y.back()+h);
    T t(x); assert(t.nodes.size()==2*x.size()-1);
    std::vector<u32> stack{0}; std::vector<bool> seen(t.nodes.size());
    while(!stack.empty()){
        u32 id=stack.back();stack.pop_back();assert(!seen[id]);seen[id]=true;
        auto v=t.nodes[id]; if(!v.lo){assert(!v.hi && v.b==v.a+1);continue;}
        auto c=v.cut; assert(v.a<c.at && c.at<v.b);
        auto l=t.nodes[v.lo],r=t.nodes[v.hi]; assert(l.a==v.a && l.b==c.at && r.a==c.at && r.b==v.b);
        auto score=[&](u32 i,u32 j){return wide(y[j]-y[i])*c.slope.den-wide(j-i)*c.slope.num;};
        assert((c.suffix?score(c.at,v.b):score(v.a,c.at))==0);
        for(u32 j=v.a+1;j<v.b;++j){assert(score(v.a,j)>=0 && score(j,v.b)>=0);++checks;}
        stack.push_back(v.lo);stack.push_back(v.hi);
    }
    assert(std::find(seen.begin(),seen.end(),false)==seen.end());++rows;
    failures+=t.stats.failures;splices+=t.stats.splices;
}
int main(){
    std::mt19937 rnd(713);
    for(u32 n=1;n<=7;++n){
        u32 limit=1;for(u32 k=0;k<n;++k)limit*=3;
        for(u32 k=0;k<limit;++k){u32 q=k;std::vector<std::int32_t>x(n);for(auto& v:x){v=int(q%3)-1;q/=3;}run(x);}
    }
    for(u32 n:{31,32,33,127,128,129,255,256,257,511,1025,2047,2048,2049,4097}){
        std::vector<std::int32_t>x(n);
        for(int mode=0;mode<7;++mode){
            for(u32 k=0;k<n;++k)
                x[k]=mode==0?0:mode==1?int(k):mode==2?-int(k):mode==3?int(rnd()%9)-4:
                mode==4?(k%2?INT32_MIN:INT32_MAX):mode==5?int((k%16)*(k%16)):int(rnd()%199991)-99995;
            run(x);
        }
    }
    assert(failures && splices);
    std::cout<<"PASS trees="<<rows<<" interior certificates="<<checks<<" corrections="<<failures<<" splices="<<splices<<'\n';
}
