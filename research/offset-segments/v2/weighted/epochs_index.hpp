// Proof-structured, finite audit of the epoch decomposition. Standard C++17.
// Actual gapped jumps, signed event wavelets, implicit keys and both FC
// transfers. Full-width origins and retained debug chains: NOT a memory claim.
#ifndef EPOCHS_INDEX_HPP
#define EPOCHS_INDEX_HPP
#include "epoch_parts.hpp"
namespace rle {
namespace ep=epoch_parts;
class EpochIndex {
public:
    mutable ep::Audit audit;
private:
    Index base;
    int g;
    struct Macro {
        int D=0,span=0;
        std::unique_ptr<peaks::Crossing> born[2];
        ep::Signed events[2];
        ep::Cascade cascade;
    };
    vector<ep::Cascade> direction;
    vector<std::unique_ptr<Macro>> macro;

    static int choose(int n) {
        int h=0,t=1;
        while(t<n) {t*=2;++h;}
        int b=1;while(b*b<h) ++b;
        return std::max(2,b);
    }

    // Directional-only binary FC, no U probes here.
    Price dkey(const ep::Entry& a) const {
        if(!a.slot) return ep::neg;
        return cross(base.recover(a.origin,a.kind,a.slot-1),
                     base.recover(a.origin,a.kind,a.slot));
    }
    void make_direction(int id) {
        auto& v=base.nodes[id];
        vector<vector<ep::Entry>> list(2);
        for(int k:{P,S}) for(int i=0;i<int(v.list[k].size());++i)
            list[k].push_back({i?v.list[k][i].x:ep::neg,id,k,i,k});
        vector<ep::Cascade*> kids;
        if(id<base.N) kids={&direction[2*id],&direction[2*id+1]};
        direction[id].make(std::move(list),kids);
        for(auto& q:direction[id].a) assert(ep::equal(dkey(q),q.x));
    }
    int step(int id,int k,int side,Price x) const {
        return direction[id].go(direction[2*id+side],k,side,x,
                                 [&](auto& q){return dkey(q);});
    }
    // P,S,T are whole-run lines in run coordinates; U is a single
    // maximum-value letter in expanded coordinates, not a U envelope.
    Summary dir(int id,int l,int r,int k,Price x) const {
        auto& v=base.nodes[id];
        if(l<=v.l&&v.r<=r) {
            Summary a{};
            for(int f:{P,S}) a[f]=base.recover(id,f,direction[id].local[f].rank(k)-1);
            a[U]=base.single(v.peak,base.pos[v.peak]);
            a[T]=base.segment(v.l,v.r);return a;
        }
        int m=(v.l+v.r)/2;
        if(r<=m) return dir(id*2,l,r,step(id,k,0,x),x);
        if(l>=m) return dir(id*2+1,l,r,step(id,k,1,x),x);
        auto a=dir(id*2,l,r,step(id,k,0,x),x),b=dir(id*2+1,l,r,step(id,k,1,x),x);
        return {preferred(a[P],join(a[T],b[P]),x),preferred(b[S],join(a[S],b[T]),x),
                preferred(a[U],b[U],x),join(a[T],b[T])};
    }

    // Color j counts from the left (f=0) or the right (f=1).
    int child(int id,int f,int j) const {
        int D=macro[id]->D;return id*D+(f?D-1-j:j);
    }
    Line born(int id,int f,int slot) const {
        auto& v=base.nodes[id];
        auto [l,r]=macro[id]->born[f]->at(slot);
        return f?base.segment(v.r-r,v.r-l):base.segment(v.l+l,v.l+r);
    }
    auto getter(int id,int f) const {
        return [this,id,f](int j,int kind,int slot) {
            if(kind==1) {++audit.crossing;return born(id,f,slot);}
            return base.recover(child(id,f,j),U,slot);
        };
    }
    Price mkey(const ep::Entry& a) const {
        ++audit.implicit;
        auto& e=macro[a.origin]->events[a.kind];
        return e.key(a.slot,getter(a.origin,a.kind));
    }
    void build_events(int id,int f) {
        auto& m=*macro[id];
        auto& v=base.nodes[id];
        int s=v.r-v.l,D=m.D;
        vector<Run> a;
        vector<int> cuts;
        for(int i=0;i<=D;++i) cuts.push_back(i*m.span);
        for(int i=0;i<s;++i) {
            int p=f?v.r-1-i:v.l+i;
            a.push_back({base.pos[p+1]-base.pos[p],base.value[p]});
        }
        m.born[f]=std::make_unique<peaks::Crossing>(s,D,cuts,peaks::complete_peaks(a));
        auto& b=*m.born[f];
        vector<Tape> list(D);
        int k=0;
        for(int j=0;j<D;++j) {
            auto& t=base.nodes[child(id,f,j)].list[U];
            auto& out=list[j];
            int i=0,end=k;
            while(end<b.size()&&(b.at(end).second-1)/m.span==j) ++end;
            while(i<int(t.size())||k<end) {
                bool old=i<int(t.size()),fresh=k<end;
                Line u=old?t[i].a:Line{},w=fresh?born(id,f,k):Line{};
                bool take=old&&(!fresh||u.length>w.length||
                                (u.length==w.length&&preferred(u,w,{0,1})==u));
                Line p=take?u:w;append(out,p,take?0:1,take?i:k);
                if(u.length==p.length) ++i;
                if(w.length==p.length) ++k;
            }
        }
        assert(k==b.size());
        m.events[f].make(list,audit);
    }
    void make_macro(int id) {
        auto& v=base.nodes[id];
        macro[id]=std::make_unique<Macro>();auto& m=*macro[id];
        m.D=1<<std::min(g,base.H-v.depth);m.span=(v.r-v.l)/m.D;
        vector<vector<ep::Entry>> list(2);
        for(int f:{0,1}) {
            build_events(id,f);
            auto& e=m.events[f].e;
            for(int i=0;i<int(e.size());++i) list[f].push_back({e[i].x,id,f,i,f});
        }
        vector<ep::Cascade*> kids;
        if(m.span>1) for(int j=0;j<m.D;++j)
            kids.push_back(&macro[id*m.D+j]->cascade);
        m.cascade.make(std::move(list),kids);
        for(auto& q:m.cascade.a) assert(ep::equal(mkey(q),q.x));
    }

    Summary aligned(int id,int l,int r,int d,int q,int f,Price x) const {
        auto& m=*macro[id];auto& v=base.nodes[id];
        assert(f?r==v.r:l==v.l);
        if(f) ++audit.suffix;else ++audit.prefix;
        auto a=dir(id,l,r,d,x);
        int p=m.cascade.local[f].rank(q);
        Line best=m.events[f].winner(p,(r-l)/m.span,getter(id,f));
        if(!f) {
            int i=a[S].first,t=v.l+((i-v.l)/m.span+1)*m.span;
            if(t<r) {
                int end=dir(id,t,r,d,x)[P].last;
                best=preferred(best,base.segment(i,end),x);++audit.tail;
            }
        } else {
            int i=a[P].last,t=v.l+((i-1-v.l)/m.span)*m.span;
            if(l<t) {
                int start=dir(id,l,t,d,x)[S].first;
                best=preferred(best,base.segment(start,i),x);++audit.tail;
            }
        }
        return {preferred(base.expanded(a[P]),base.single(l,base.pos[l]),x),
                preferred(base.expanded(a[S]),base.single(r-1,base.pos[r]-1),x),
                preferred(base.expanded(best),a[U],x),base.expanded(a[T])};
    }
    Summary fork(int id,int l,int r,Price x) const {
        auto& a=base.nodes[id].aug;
        int n=int(a.size()),i=0,j=n/g;
        while(i<j) {
            int m=(i+j)/2;
            if(before(x,a[(m+1)*g-1].price)) j=m;else i=m+1;
        }
        int p=base.pred(id,i*g,std::min(i*g+g-1,n),x);
        ++audit.forks;
        return base.solve(id,l,r,p,x);
    }
    Summary solve(int id,int l,int r,int d,int q,int depth,Price x) const {
        audit.maxdepth=std::max(audit.maxdepth,depth);
        auto& v=base.nodes[id];
        assert(v.l<=l&&l<r&&r<=v.r);
        if(id>=base.N) return base.fragment(l,base.pos[l],base.pos[r],x);
        auto& m=*macro[id];
        auto sub=[&](int j,int a,int b) {
            int u=id,k=d;
            for(int bit=m.D/2;bit;bit/=2) {
                int side=int((j&bit)!=0);
                k=step(u,k,side,x);u=u*2+side;
            }
            int p=0;
            if(m.span>1) p=m.cascade.go(macro[u]->cascade,q,j,x,
                                         [&](auto& z){return mkey(z);});
            ++audit.steps;
            return solve(u,a,b,k,p,depth+1,x);
        };
        int left=(l-v.l)/m.span,right=(r-1-v.l)/m.span;
        if(left==right) return sub(left,l,r);
        int a=v.l+left*m.span,b=v.l+(right+1)*m.span;
        Summary ans{};bool first=true;
        auto push=[&](Summary w){ans=first?w:combine(ans,w,x);first=false;};
        if(l>a) {a+=m.span;push(sub(left,l,a));}
        if(r<b) b-=m.span;
        if(a<b) {
            if(a==v.l) push(aligned(id,a,b,d,q,0,x));
            else if(b==v.r) push(aligned(id,a,b,d,q,1,x));
            else push(fork(id,a,b,x));
        }
        if(b<r) push(sub(right,b,r));
        assert(!first);return ans;
    }
public:
    explicit EpochIndex(const vector<Run>& a,int group=0):
        base(a,choose(int(a.size())),false),g(group?group:choose(int(a.size()))),
        direction(2*base.N),macro(base.N) {
        assert(g>0&&g<=30);
        for(int id=2*base.N-1;id>0;--id) make_direction(id);
        for(int id=base.N-1;id>0;--id)
            if(base.nodes[id].depth%g==0) make_macro(id);
    }
    vector<Price> keys() const {
        auto out=base.keys();
        for(auto& m:macro) if(m) for(auto& e:m->events)
            for(auto& t:e.e) if(t.x.d) out.push_back(t.x);
        std::sort(out.begin(),out.end(),ep::before);
        out.erase(std::unique(out.begin(),out.end(),ep::equal),out.end());
        return out;
    }
    Summary query(int l,int r,Price x) const {
        auto& b=base.pos;
        assert(0<=l&&l<r&&r<=b[base.z]&&0<x.d&&x.d<=2000000);
        assert(-4000000000000LL<=x.p&&x.p<=4000000000000LL);
        int i=int(std::upper_bound(b.begin(),b.end(),l)-b.begin())-1;
        int j=int(std::upper_bound(b.begin(),b.end(),r-1)-b.begin())-1;
        if(i==j) {++audit.same;return base.fragment(i,l,r,x);}
        Summary ans{};bool first=true;
        auto push=[&](Summary w){ans=first?w:combine(ans,w,x);first=false;};
        if(l!=b[i]) {push(base.fragment(i,l,b[i+1],x));++i;++audit.partial;}
        int end=r==b[j+1]?j+1:j;
        if(i<end) {
            int d=direction[1].root(x),q=macro[1]->cascade.root(x);
            ll f=audit.forks;push(solve(1,i,end,d,q,1,x));
            int used=int(audit.forks-f);
            assert(used<=1);audit.maxfork=std::max(audit.maxfork,used);
        }
        if(end==j) {push(base.fragment(j,b[j],r,x));++audit.partial;}
        assert(!first);return ans;
    }
};
} // namespace rle
#endif
