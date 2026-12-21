// SPDX-License-Identifier: Apache-2.0
#pragma once
#include "index.hpp"

namespace omss::peel {

// Two persistent convex chains per dyadic block of prefix vertices. These
// are primitives for the unit-duration peel, not a complete range index.
class Geometry {
public:
    using u32 = std::uint32_t;
    using i64 = std::int64_t;
    using wide = __int128;
    struct Cut { u32 at; bool suffix; Price slope; };
    struct Counts { std::uint64_t nodes=0, selects=0, steps=0, comparisons=0, blocks=0; };
private:
    struct Cell { u32 size, lo, hi; }; // at a leaf: hi == 0 and lo is a vertex
    std::vector<i64> y{0};
    std::vector<Cell> cells{{0,0,0}};
    std::array<std::vector<u32>,2> roots;
    u32 base=1;
    Counts build;
    static int sign(wide v) { return (v>0)-(v<0); }
    u32 count(u32 c) const { return cells[c].size; }
    u32 node(u32 n, u32 lo, u32 hi) {
        if (cells.size() >= std::numeric_limits<u32>::max())
            throw std::length_error("peel node index");
        cells.push_back({n,lo,hi}); ++build.nodes;
        return static_cast<u32>(cells.size()-1);
    }
    u32 join(u32 l, u32 r) {
        // Unary chains can be suppressed: rank selection uses subtree sizes.
        return !l ? r : !r ? l : node(count(l)+count(r),l,r);
    }
    u32 select(u32 c, u32 i, Counts* stats) const {
        if(stats) ++stats->selects;
        while(cells[c].hi) {
            if(stats) ++stats->steps;
            const auto v=cells[c];
            if(i<count(v.lo)) c=v.lo;
            else { i-=count(v.lo); c=v.hi; }
        }
        return cells[c].lo;
    }
    u32 clip(u32 c,u32 k,bool first) {
        if(!k) return 0;
        if(k==count(c)) return c;
        const auto v=cells[c]; // pool can grow
        const u32 fixed=first?v.lo:v.hi;
        if(k<=count(fixed)) return clip(fixed,k,first);
        return first?join(fixed,clip(v.hi,k-count(fixed),true))
                    :join(clip(v.lo,k-count(fixed),false),fixed);
    }
    // Compare the slopes (a,b), (c,d) for H = ±Y + epsilon*i*i.
    // The secondary comparison is exact: (b*b-a*a)/(b-a) = a+b.
    int slopes(u32 a,u32 b,u32 c,u32 d,bool upper,Counts* stats) const {
        if(stats) ++stats->comparisons;
        const wide w=wide(y[b]-y[a])*(d-c)-wide(y[d]-y[c])*(b-a);
        return w ? (upper?-sign(w):sign(w)) : sign(wide(a)+b-c-d);
    }
    template<class Lower> u32 turn(u32 t, Lower lower, Counts* stats) const {
        u32 l=0,r=count(t)-1;
        while(l<r) {
            const u32 m=l+(r-l)/2;
            if(lower(select(t,m,stats),select(t,m+1,stats))) l=m+1; else r=m;
        }
        return l;
    }
    u32 combine(u32 l,u32 r,bool upper) {
        if(!l || !r) return l?l:r;
        auto contact=[&](u32 tree) {
            return turn(tree,[&](u32 a,u32 b){
                auto support=[&](u32 t) {
                    const u32 i=turn(t,[&](u32 u,u32 v) {
                        return slopes(u,v,a,b,upper,&build)<0;
                    },&build);
                    return select(t,i,&build);
                };
                const u32 i=support(l), j=support(r);
                return slopes(a,b,i,j,upper,&build)<0;
            },&build);
        };
        const u32 i=contact(l),j=contact(r);
        return join(clip(l,i+1,true),clip(r,count(r)-j,false));
    }
    template<class F> void visit(u32 l,u32 r,bool upper,F f,Counts* stats) const {
        // Inclusive vertex interval; no walk to the ambient root for a short run.
        if(l>r || r>=y.size()) throw std::out_of_range("peel vertex interval");
        l+=base; r+=base+1;
        auto one=[&](u32 j){ if(stats) ++stats->blocks; f(roots[upper][j]); };
        while(l<r) {
            if(l&1) one(l++);
            if(r&1) one(--r);
            l/=2; r/=2;
        }
    }
public:
    explicit Geometry(const std::vector<std::int32_t>& row) {
        if(row.empty() || row.size()>detail::Array::limit)
            throw std::invalid_argument("peel array length");
        y.reserve(row.size()+1);
        for(auto x:row) y.push_back(y.back()+x);
        while(base<y.size()) base*=2;
        for(auto& tree:roots) tree.assign(2*base,0);
        for(u32 i=0;i<y.size();++i) roots[0][base+i]=roots[1][base+i]=node(1,i,0);
        for(unsigned side=0;side!=2;++side) {
            auto& t=roots[side];
            for(u32 j=base-1;j;--j) t[j]=combine(t[j*2],t[j*2+1],side!=0);
        }
    }
    const Counts& build_counts() const { return build; }
    std::size_t retained_bytes() const {
        return sizeof(*this)+y.capacity()*sizeof(i64)+cells.capacity()*sizeof(Cell)
              +(roots[0].capacity()+roots[1].capacity())*sizeof(u32);
    }
    wide height(u32 i,Price p) const { return wide(y[i])*p.den-wide(i)*p.num; }
    // Minimum or maximum adjusted height, with either end of a tied extremal face.
    u32 extreme(u32 l,u32 r,Price p,bool maximum,bool latest,Counts* stats=nullptr) const {
        if(!p.den) throw std::invalid_argument("zero denominator");
        auto better=[&](u32 i,u32 j) {
            if(stats) ++stats->comparisons;
            const wide h=height(i,p)-height(j,p);
            return h ? (maximum?h>0:h<0) : (latest?i>j:i<j);
        };
        u32 best=l;
        visit(l,r,maximum,[&](u32 t) {
            auto i=select(t,turn(t,[&](u32 u,u32 v){return better(v,u);},stats),stats);
            if(better(i,best)) best=i;
        },stats);
        return best;
    }
    // Minimum of both proper boundary averages over every t in [l,r].
    Cut cut(u32 a,u32 b,u32 l,u32 r,Counts* stats=nullptr) const {
        if(!(a<l && l<=r && r<b && b<y.size())) throw std::out_of_range("peel cut");
        Cut best{l,false,{y[l]-y[a],l-a}};
        for(unsigned side=0;side<2;++side) {
            const bool suffix=side!=0;
            auto slope=[&](u32 t)->Price { return suffix?Price{y[b]-y[t],b-t}:Price{y[t]-y[a],t-a}; };
            auto lower=[&](Price u,Price v){ if(stats) ++stats->comparisons; return detail::less(u,v); };
            visit(l,r,suffix,[&](u32 t){
                const u32 i=select(t,turn(t,[&](u32 u,u32 v){ return lower(slope(v),slope(u)); },stats),stats);
                if(lower(slope(i),best.slope)) best={i,suffix,slope(i)};
            },stats);
        }
        return best;
    }
};
}
