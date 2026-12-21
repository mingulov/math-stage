// SPDX-License-Identifier: Apache-2.0
#pragma once
#include "peel_tree.hpp"
namespace omss::chronological {
using u32=std::uint32_t;
using i64=std::int64_t;
using wide=__int128;
struct Stats {
    std::uint64_t alloc_cells=0,collisions=0,pops=0,touches=0,keys=0,augmented=0,median_probes=0;
};
struct Work { std::uint64_t root=0,bridge=0,visits=0; };
namespace impl {
struct Line {u32 a,b,x; i64 y;};
inline bool better(const Line& a,const Line& b,Price p) {
    const wide v=wide(a.y-b.y)*p.den-(wide(a.x)-b.x)*p.num;
    return v ? v>0 : a.x!=b.x?a.x<b.x:a.a<b.a;
}
struct Node {
    u32 a=0,b=0,u=0,v=0,left=0,right=0,line=0,first=0,end=0,weight=0,convert=0;
    bool chain=false;
    std::vector<u32> lines;
    std::vector<Price> keys;
    std::vector<std::array<u32,3>> ranks;
};
class Cascade {
    std::vector<Node> ns{Node{}};
    std::vector<Line> ls{Line{}};
    std::vector<u32> ord{0};
    u32 root=0;
    static u32 width(u32 v){return detail::width(v);}
    u32 leaf(Line z) {
        const auto i=u32(ls.size()); ls.push_back(z);ord.push_back(0);
        Node n; n.line=i;n.a=n.u=z.a;n.b=n.v=z.b;ns.push_back(std::move(n));return u32(ns.size()-1);
    }
    u32 merge(u32 a,u32 b,bool c=false,u32 w=0) {
        if(!a || !b) return a?a:b;
        Node v;v.left=a;v.right=b;v.chain=c;v.weight=w;
        v.a=std::min(ns[a].a,ns[b].a);v.b=std::max(ns[a].b,ns[b].b);
        v.u=std::max(ns[a].u,ns[b].u);v.v=std::min(ns[a].v,ns[b].v);
        ns.push_back(std::move(v));return u32(ns.size()-1);
    }
    bool has(u32 n,u32 l)const{return ns[n].first<=ord[l] && ord[l]<ns[n].end;}
    void number(u32 v,u32& next) {
        auto& n=ns[v]; n.first=next;
        if(n.line) ord[n.line]=next++;
        else {number(n.left,next);number(n.right,next);} n.end=next;
    }
    bool bad(u32 i,u32 j,u32 k)const {
        const auto& a=ls[i];const auto& b=ls[j];const auto& c=ls[k];
        return wide(c.y-b.y)*(b.x-a.x)>=wide(b.y-a.y)*(c.x-b.x);
    }
    bool parallel(u32 a,u32 b)const{return ls[a].y!=ls[b].y?ls[a].y>ls[b].y:ls[a].a<ls[b].a;}
    Price cross(u32 a,u32 b)const{return {ls[a].y-ls[b].y,ls[a].x-ls[b].x};}
    u32 direction(const std::vector<i64>& y,u32 a,u32 b,bool high) {
        if(b-a==1) return leaf({a,b,high?a:u32(y.size()-1)-a,high?y[a]:-y[a]});
        const u32 m=(a+b)/2,l=direction(y,a,m,high),r=direction(y,m,b,high);return merge(l,r);
    }
    u32 group(const peel::Tree& tree,const std::vector<i64>& y,u32 v) {
        const auto a=tree.nodes[v].a,b=tree.nodes[v].b,m=b-a;
        auto label=[&](u32 i){const auto& t=tree.nodes[i];return leaf({t.a,t.b,t.b-t.a,y[t.b]-y[t.a]});};
        if(m==1) {auto i=label(v);ns[i].convert=1;return i;}
        const u32 scale=1U<<(width(m)-1);
        std::vector<u32> side,chain,w{0};std::vector<bool> right;
        auto add=[&](u32 i,bool r){
            side.push_back(group(tree,y,i));right.push_back(r);w.push_back(w.back()+tree.nodes[i].b-tree.nodes[i].a);
        };
        for(;;) {
            const auto t=tree.nodes[v];chain.push_back(label(v));
            if(t.cut.at-t.a>=scale){add(t.hi,true);v=t.lo;}
            else if(t.b-t.cut.at>=scale){add(t.lo,false);v=t.hi;}
            else {add(t.lo,false);add(t.hi,true);break;}
        }
        chain.push_back(0);
        using Trip=std::array<u32,3>;
        auto weight=[&](auto&& self,u32 i,u32 j)->Trip {
            if(i+1==j) return {right[i]?0:side[i],right[i]?side[i]:0,chain[i]};
            const u32 total=w[j]-w[i],target=w[i]+(total+1)/2;
            u32 lo=i+1,hi=j;
            while(lo<hi){++stats.median_probes;u32 h=(lo+hi)/2;if(w[h]<target)lo=h+1;else hi=h;}
            const u32 k=lo-1;
            const auto L=i<k?self(self,i,k):Trip{},M=self(self,k,k+1),R=k+1<j?self(self,k+1,j):Trip{};
            Trip ans{};for(unsigned c=0;c<3;++c){
                const bool nest=c==2;const u32 wt=nest?0:total;
                ans[c]=merge(merge(L[c],M[c],nest,wt),R[c],nest,wt);
            }
            return ans;
        };
        auto z=weight(weight,0,u32(side.size()));ns[z[2]].convert=m;
        return merge(merge(z[0],z[1],false,m),z[2],false,m);
    }
    struct Builder {
        struct Cell{int h;u32 first,last,lo=0,hi=0;};
        Cascade& o;
        std::vector<Cell> cs{{-1,0,0}};
        std::vector<u32> prev,next;
        std::vector<std::vector<std::pair<u32,u32>>> buckets;
        std::vector<std::vector<u32>> bare;
        u32 owner=0;
        Builder(Cascade& v,u32 n):o(v),prev(v.ls.size()),next(v.ls.size()),buckets(n+1),bare(v.ns.size()) {
            u32 ord=0;o.number(o.root,ord);
            const auto h=build(o.root);
            for(auto x=cs[h].first;x;x=next[x]) bare[o.root].push_back(x);
            for(auto& row:buckets)for(auto [c,x]:row)bare[c].push_back(x);
            augment(o.root);
        }
        u32 cell(int h,u32 f,u32 l,u32 a=0,u32 b=0) {
            cs.push_back({h,f,l,a,b});if(h>=0)++o.stats.alloc_cells;return u32(cs.size()-1);
        }
        void note(u32 x){
            const auto& n=o.ns[owner];
            const u32 c=o.has(n.left,x)?n.left:n.right;
            buckets[o.ls[x].x].push_back({c,x});++o.stats.touches;
        }
        void stitch(u32 a,u32 b) {
            if(!a || !b)return;
            for(;;) {
                u32 u=cs[a].last,v=cs[b].first;
                if(prev[u] && o.bad(prev[u],u,v)){cs[a].last=prev[u];next[prev[u]]=0;prev[u]=0;note(u);}
                else if(next[v] && o.bad(u,v,next[v])){cs[b].first=next[v];prev[next[v]]=0;next[v]=0;note(v);}
                else{note(u);note(v);next[u]=v;prev[v]=u;return;}
                ++o.stats.pops;
            }
        }
        u32 convert(u32& x,u32 base,int h) {
            if(!x || o.ls[x].x>=base+(1U<<h))return 0;
            if(h==0){u32 cur=x;x=next[x];return cell(0,cur,cur);}
            auto a=convert(x,base,h-1),b=convert(x,base+(1U<<(h-1)),h-1);
            return cell(h,cs[a?a:b].first,cs[b?b:a].last,a,b);
        }
        u32 pad(u32 v,int h){
            while(cs[v].h<h){auto c=cs[v];v=cell(c.h+1,c.first,c.last,v);}
            return v;
        }
        std::pair<u32,u32> expose(u32 v,u32 m){
            const auto c=cs[v];auto l=c.lo,r=c.hi;
            if(o.ls[c.last].x<m){cs[l].first=c.first;cs[l].last=c.last;return {l,0};}
            if(o.ls[c.first].x>=m){cs[r].first=c.first;cs[r].last=c.last;return {0,r};}
            cs[l].first=c.first;cs[r].last=c.last;
            next[cs[l].last]=0;prev[cs[r].first]=0;return {l,r};
        }
        u32 overlay(u32 a,u32 b,u32 base) {
            if(!a||!b)return a?a:b;
            ++o.stats.collisions; int h=cs[a].h;
            if(!h){auto x=cs[a].first,y=cs[b].first;note(x);note(y);return o.parallel(x,y)?a:b;}
            u32 mid=base+(1U<<(h-1));auto [al,ar]=expose(a,mid);auto [bl,br]=expose(b,mid);
            auto l=overlay(al,bl,base),r=overlay(ar,br,mid);stitch(l,r);
            cs[a]={h,cs[l?l:r].first,cs[r?r:l].last,l,r};return a;
        }
        u32 build(u32 id) {
            auto& v=o.ns[id];u32 h;
            if(v.line)h=cell(-1,v.line,v.line);
            else{
                u32 a=build(v.left),b=build(v.right);owner=id;
                if(v.weight){int ht=int(width(v.weight));a=pad(a,ht);b=pad(b,ht);h=overlay(a,b,0);}
                else{
                    if(o.ls[cs[a].first].x>o.ls[cs[b].first].x)std::swap(a,b);
                    stitch(a,b);h=cell(-1,cs[a].first,cs[b].last);
                }
            }
            if(v.convert){auto x=cs[h].first;h=convert(x,0,int(width(v.convert)));}
            return h;
        }
        void augment(u32 id) {
            auto& v=o.ns[id];if(v.left){augment(v.left);augment(v.right);}
            auto& lines=v.lines;const auto& pts=bare[id];
            for(std::size_t i=0;i<pts.size();){
                u32 z=pts[i++];while(i<pts.size()&&o.ls[pts[i]].x==o.ls[z].x){if(o.parallel(pts[i],z))z=pts[i];++i;}
                while(lines.size()>=2 && o.bad(lines[lines.size()-2],lines.back(),z))lines.pop_back();
                lines.push_back(z);
            }
            std::reverse(lines.begin(),lines.end());
            std::array<u32,3> ranks{};v.ranks.push_back(ranks);
            for(;;){
                int use=-1;Price best{};
                auto take=[&](int i,Price p){if(use<0||detail::less(p,best)){use=i;best=p;}};
                u32 k=ranks[0];
                if(k+1<lines.size())take(0,o.cross(lines[k],lines[k+1]));
                for(unsigned j=1;j<=2;++j){
                    const auto& keys=o.ns[j==1?v.left:v.right].keys;
                    u32 idx=2*ranks[j]+1;if(idx<keys.size())take(int(j),keys[idx]);
                }
                if(use<0)break;
                v.keys.push_back(best);++ranks[unsigned(use)];v.ranks.push_back(ranks);
            }
            o.stats.keys+=lines.empty()?0:lines.size()-1;o.stats.augmented+=v.keys.size();
        }
    };
public:
    Stats stats;
    void init(const std::vector<i64>& y,const peel::Tree* tree,bool high=false){
        u32 n=u32(y.size()-1);
        root=tree?group(*tree,y,0):direction(y,0,n+1,high);
        Builder builder(*this,n);
    }
    Line query(u32 a,u32 b,Price p,Work* work)const {
        u32 best=0;
        auto visit=[&](auto&& self,u32 id,u32 k,u32 inherited)->void{
            if(work)++work->visits;
            const auto& n=ns[id];const bool full=a<=n.a && n.b<=b;
            if(!full && (!n.left || (n.chain?!(a<=n.u && n.v<=b):(n.b<=a || b<=n.a))))return;
            const auto& ranks=n.ranks[k];
            const u32 z=inherited && has(id,inherited)?inherited:n.lines[ranks[0]];
            if(full){if(!best || better(ls[z],ls[best],p))best=z;return;}
            for(unsigned j=1;j<=2;++j){
                const u32 c=j==1?n.left:n.right;const auto& keys=ns[c].keys;
                u32 t=2*ranks[j];if(t<keys.size()){if(work)++work->bridge;if(!detail::less(p,keys[t]))++t;}
                self(self,c,t,z);
            }
        };
        const auto& keys=ns[root].keys;u32 l=0,r=u32(keys.size());
        while(l<r){if(work)++work->root;u32 m=(l+r)/2;if(!detail::less(p,keys[m]))l=m+1;else r=m;}
        visit(visit,root,l,0);if(!best)throw std::logic_error("empty contained query");return ls[best];
    }
    std::size_t retained_bytes()const {
        std::size_t s=sizeof(*this)+ns.capacity()*sizeof(Node)+ls.capacity()*sizeof(Line)+ord.capacity()*sizeof(u32);
        for(const auto& n:ns)s+=n.lines.capacity()*sizeof(u32)+n.keys.capacity()*sizeof(Price)+n.ranks.capacity()*sizeof(std::array<u32,3>);
        return s;
    }
};
}
class Index {
    std::vector<i64> y{0};
    impl::Cascade high,low,middle;
    static bool wins(Answer a, Answer b){return a.score!=b.score?a.score>b.score:a.j-a.i!=b.j-b.i?a.j-a.i<b.j-b.i:a.i<b.i;}
public:
    peel::Tree::Counts tree_stats;
    explicit Index(const std::vector<std::int32_t>& row) {
        if(row.empty() || row.size()>detail::Array::limit)throw std::invalid_argument("chronological array length");
        y.reserve(row.size()+1);for(auto t:row)y.push_back(y.back()+t);
        {peel::Tree tree(row);tree_stats=tree.stats;middle.init(y,&tree);}
        low.init(y,nullptr,false);high.init(y,nullptr,true);
    }
    std::array<Stats,3> counters()const{return {high.stats,low.stats,middle.stats};}
    std::size_t retained_bytes()const{return sizeof(*this)+y.capacity()*sizeof(i64)+high.retained_bytes()+low.retained_bytes()+middle.retained_bytes()-3*sizeof(impl::Cascade);}
    Answer query(u32 l,u32 r,Price p,Work* work=nullptr)const {
        if(l>=r || r>=y.size() || !p.den)throw std::invalid_argument("chronological query");
        auto ans=[&](u32 i,u32 j)->Answer{return {wide(y[j]-y[i])*p.den-wide(j-i)*p.num,i,j};};
        const auto e=high.query(l,r+1,p,work).a,s=low.query(l,r+1,p,work).a;
        if(s<e)return ans(s,e);
        auto z=middle.query(e,s,p,work);auto best=ans(z.a,z.b);
        if(l<e){auto q=ans(low.query(l,e,p,work).a,e);if(wins(q,best))best=q;}
        if(s<r){auto q=ans(s,high.query(s+1,r+1,p,work).a);if(wins(q,best))best=q;}
        return best;
    }
};
}
