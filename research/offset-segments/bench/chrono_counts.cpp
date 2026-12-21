// SPDX-License-Identifier: Apache-2.0
#include "../range/chronological.hpp"
#include <cassert>
#include <cstddef>
#include <cstdlib>
#include <iostream>
#include <new>
#include <random>
// Single-threaded measurement of requested C++ heap bytes, not RSS. Prefix
// with an alignment-sized header so the caller still gets max_align_t.
namespace meter {
struct alignas(std::max_align_t) Head { std::size_t n; };
constexpr std::size_t stride=alignof(std::max_align_t);
static_assert(sizeof(Head)<=stride);
std::size_t live=0,peak=0;
void* alloc(std::size_t n) {
    auto p=static_cast<char*>(std::malloc(n+stride));if(!p)throw std::bad_alloc();
    reinterpret_cast<Head*>(p)->n=n;live+=n;peak=std::max(peak,live);return p+stride;
}
void release(void* ptr){if(ptr){auto p=static_cast<char*>(ptr)-stride;live-=reinterpret_cast<Head*>(p)->n;std::free(p);}}
}
void* operator new(std::size_t n){return meter::alloc(n);}
void operator delete(void* p)noexcept{meter::release(p);}
void operator delete(void* p,std::size_t)noexcept{meter::release(p);}
void* operator new[](std::size_t n){return meter::alloc(n);}
void operator delete[](void* p)noexcept{meter::release(p);}
void operator delete[](void* p,std::size_t)noexcept{meter::release(p);}
using u32=std::uint32_t;
int main(){
    std::cout<<"family\tn\tk\tqueries\ttree_comparisons\tmedian_probes\ttrie_cells\tcollisions\tpops\ttouches\tkeys\taugmented\tchrono_retained_heap\tchrono_peak_heap\tpacked_retained_heap\tpacked_peak_heap\tmax_chrono_root\tmax_chrono_bridge\tmax_chrono_visits\tmax_packed_probes\n";
    for(u32 n:{64,128,256,512,1024,2048,4096})for(std::string family:{"flat","rising","notched","alternating","random"}){
        std::vector<std::int32_t> row(n);std::mt19937 rnd(n);
        for(u32 i=0;i<n;++i)row[i]=family=="flat"?0:family=="rising"?int(i):family=="notched"?int(i)-int(3*(i%32==31)):
            family=="alternating"?(i%2?-int(i):int(i)):int(rnd()%20001)-10000;
        auto pre=meter::live;meter::peak=pre;omss::chronological::Index x(row);
        auto xr=meter::live-pre,xp=meter::peak-pre;pre=meter::live;meter::peak=pre;
        omss::Index y(row);auto yr=meter::live-pre,yp=meter::peak-pre;
        std::uint64_t med=0,alloc=0,col=0,pops=0,touch=0,keys=0,aug=0;
        for(auto s:x.counters()){med+=s.median_probes;alloc+=s.alloc_cells;col+=s.collisions;pops+=s.pops;touch+=s.touches;keys+=s.keys;aug+=s.augmented;}
        auto t=x.tree_stats;
        for(u32 k:{1U,3U,16U,n/2,n}){
            std::uint64_t root=0,bridge=0,visits=0,old=0;
            for(u32 j=0;j<64;++j){
                u32 l=std::uniform_int_distribution<u32>(0,n-k)(rnd);omss::Price p{j%2?row[l]:int(rnd()%5000)-2500,1+j%3};
                omss::chronological::Work w;omss::QueryStats o;
                const auto before=meter::live;meter::peak=before;
                auto a=x.query(l,l+k,p,&w),b=y.query(l,l+k,p,&o);
                if(a.score!=b.score || a.i!=b.i || a.j!=b.j || meter::peak!=before)std::abort();
                root=std::max(root,w.root);bridge=std::max(bridge,w.bridge);visits=std::max(visits,w.visits);
                old=std::max(old,std::uint64_t(o.root)+o.bridge);
            }
            std::cout<<family<<'\t'<<n<<'\t'<<k<<'\t'<<64;
            for(auto a:{t.geometry.comparisons+t.probes.comparisons,med,alloc,col,pops,touch,keys,aug,
                  std::uint64_t(xr),std::uint64_t(xp),std::uint64_t(yr),std::uint64_t(yp),root,bridge,visits,old})
                std::cout<<'\t'<<a;
            std::cout<<'\n';
        }
    }
}
