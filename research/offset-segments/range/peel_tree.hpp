// SPDX-License-Identifier: Apache-2.0
#pragma once
#include "peel_geometry.hpp"

namespace omss::peel {

// Full ordered, price-independent candidate tree. Inputs are never padded with
// additional candidate leaves. Node indexes are stable across vector growth.
class Tree {
    using u32=Geometry::u32;
public:
    struct Node { u32 a,b,lo=0,hi=0; Geometry::Cut cut{}; };
    struct Counts {
        Geometry::Counts geometry, probes;
        std::uint64_t attempts=0,failures=0,emitted=0,splices=0,summary_tests=0;
        std::size_t reserved_heap_bound=0;
    };
    std::vector<Node> nodes;
    Counts stats;
private:
    struct Rec { u32 a,b; Geometry::Cut cut; u32 next=0; };
    struct Trace {
        u32 a,b,first=0,last=0,size=0;
        std::array<u32,4> marks{};
        bool correction=false;
    };
    struct Runs {
        u32 a,b,c=1,d=0;
        template<class F> void each(F f) const { if(a<=b) f(a,b); if(c<=d) f(c,d); }
    };
    struct Builder {
        Tree& out; Geometry g;
        std::vector<Rec> pool{{}};
        std::vector<u32> scale{4},quota{1},todo{0},level;
        Builder(Tree& result,const std::vector<std::int32_t>& x):out(result),g(x),level(x.size()+1) {
            const u32 n=static_cast<u32>(x.size());
            while(std::uint64_t(8)*scale.back()*scale.back()<=n) {
                scale.push_back(scale.back()*scale.back());
                quota.push_back(std::max(2U,quota.back()*quota.back()));
            }
            u32 j=0;
            for(u32 m=0;m<=n;++m) {
                if(j+1<scale.size() && 8*scale[j+1]<=m) ++j;
                level[m]=j;
            }
            out.stats.geometry=g.build_counts();
            out.nodes.reserve(2*n-1); out.nodes.push_back({0,n});
            while(!todo.empty()) {
                u32 id=todo.back(); todo.pop_back();
                const u32 a=out.nodes[id].a,b=out.nodes[id].b;
                if(b-a==1) continue;
                if(b-a<32) {
                    const auto h=split(id,cut(a,b,{a+1,b-1}));
                    todo.push_back(h);todo.push_back(h+1);continue;
                }
                const u32 scale_id=level[b-a],L=a+2*scale[scale_id];
                const Trace tr=attempt(scale_id,a,b,0,0);
                for(u32 k=tr.first;k;k=pool[k].next) {
                    const auto v=pool[k]; const u32 h=split(id,v.cut);
                    if(!v.next && tr.correction) {
                        todo.push_back(h); todo.push_back(h+1); break;
                    }
                    const bool left=v.cut.at<=L;
                    todo.push_back(left?h:h+1); id=left?h+1:h;
                    if(!v.next) todo.push_back(id);
                }
            }
            // Sum of live fixed/growing arrays at maximum capacity. Multiplying
            // by two also covers old + new storage during vector reallocation.
            const auto temp=g.retained_bytes()+pool.capacity()*sizeof(Rec)+
                (scale.capacity()+quota.capacity()+todo.capacity()+level.capacity())*sizeof(u32);
            out.stats.reserved_heap_bound=2*(out.retained_bytes()+temp); // excludes allocator metadata, stack and caller's input
        }
        u32 split(u32 id,Geometry::Cut c) {
            const u32 a=out.nodes[id].a,b=out.nodes[id].b,h=static_cast<u32>(out.nodes.size());
            out.nodes[id]={a,b,h,h+1,c};
            out.nodes.push_back({a,c.at});out.nodes.push_back({c.at,b});return h;
        }
        Geometry::Cut cut(u32 a,u32 b,Runs runs) {
            Geometry::Cut best{0,false,{}};
            runs.each([&](u32 l,u32 r){
                auto t=g.cut(a,b,l,r,&out.stats.probes);
                if(!best.at || detail::less(t.slope,best.slope)) best=t;
            });
            return best;
        }
        void emit(Trace& t,Rec rec,u32 L) {
            if(pool.size()>=std::numeric_limits<u32>::max()) throw std::length_error("peel trace index");
            u32 k=static_cast<u32>(pool.size()); rec.next=0; pool.push_back(rec);
            if(t.last) pool[t.last].next=k; else t.first=k;
            t.last=k;++t.size;++out.stats.emitted;
            const bool right=rec.cut.at>L,kind=rec.cut.suffix;
            (right?t.b:t.a)=rec.cut.at;
            t.marks[kind]=k;
            if(right!=kind) t.marks[2+int(kind)]=k;
        }
        void splice(Trace& t,const Trace& u) {
            if(t.last) pool[t.last].next=u.first; else t.first=u.first;
            t.last=u.last; t.size+=u.size; t.a=u.a; t.b=u.b;
            for(unsigned k=0;k<4;++k) if(u.marks[k]) t.marks[k]=u.marks[k];
            ++out.stats.splices;
        }
        bool ok(Runs runs,const Rec& v,bool upper) {
            auto p=v.cut.slope;
            bool good=true;
            runs.each([&](u32 l,u32 r) {
                if(!good) return;
                ++out.stats.summary_tests;
                auto i=g.extreme(l,r,p,upper,false,&out.stats.probes);
                good=upper?g.height(i,p)<=g.height(v.b,p):g.height(i,p)>=g.height(v.a,p);
            });
            return good;
        }
        Trace attempt(u32 j,u32 a,u32 b,u32 u,u32 v) {
            ++out.stats.attempts;
            const u32 B=scale[j],L=a+2*B,R=b-2*B;
            const Runs middle=u?Runs{L+1,u,v,R-1}:Runs{L+1,R-1};
            Trace t{a,b};
            if(!j) emit(t,{a,b,cut(a,b,{a+1,L,R,b-1})},L);
            else while(t.a-a<B && b-t.b<B && t.size<quota[j]) {
                const auto child=attempt(j-1,t.a,t.b,L,R); splice(t,child);
            }
            bool pass=true;
            for(unsigned s=0;s<2 && pass;++s) for(unsigned m:{0U,1U,2+s}) {
                if(t.marks[m] && !ok(middle,pool[t.marks[m]],s!=0)){pass=false; break;}
            }
            if(pass) return t;
            ++out.stats.failures;
            Trace fix{a,b};
            for(u32 k=t.first;k;k=pool[k].next) {
                const Rec old=pool[k];
                if(!ok(middle,old,false) || !ok(middle,old,true)) {
                    emit(fix,{old.a,old.b,cut(old.a,old.b,middle)},u?u:L);
                    fix.correction=true;return fix;
                }
                emit(fix,old,L);
            }
            throw std::logic_error("inconsistent peel summary");
        }
    };
public:
    explicit Tree(const std::vector<std::int32_t>& row) { Builder builder(*this,row); }
    std::size_t retained_bytes() const { return sizeof(*this)+nodes.capacity()*sizeof(Node); }
};
}
