// A semantic implementation of the RLE range jump index.
// Actual packed jump fields + unary tapes; full-width audit catalogs,
// FC ranks and explicit FC origins are kept to make cross-checks possible.
// The binary merge is in descending EXPANDED lengths, not number of runs.
#ifndef RLE_RANGE_INDEX_HPP
#define RLE_RANGE_INDEX_HPP
#include "wpomss.hpp"
#include "laminar.hpp"
#include <array>
namespace rle {
using std::vector;
using weighted::ll;
using weighted::Run;
using weighted::Line;
using weighted::Price;
using weighted::preferred;
using weighted::cross;
enum {P,S,U,T};
using Summary=std::array<Line,4>;

inline Line join(Line a,Line b) {
    assert(a.last==b.first);
    return {a.length+b.length,a.mass+b.mass,a.first,b.last};
}
inline Summary combine(const Summary& a,const Summary& b,Price x) {
    return {preferred(a[P],join(a[T],b[P]),x),preferred(b[S],join(a[S],b[T]),x),
            preferred(preferred(a[U],b[U],x),join(a[S],b[P]),x),join(a[T],b[T])};
}
inline bool before(Price a,Price b) {
    if(!a.d||!b.d) return !a.d&&b.d; // d=0 is the first activation
    return weighted::earlier(a,b);
}
struct Counters {
    ll keys=0,born=0,holes=0,bridges=0,same=0,partial=0,jumps=0;
    int max_steps=0;
};

struct Record {
    Line a;Price x;
    int from=-1,position=-1;
    int birth=0;
    vector<int> at;
};
using Tape=vector<Record>;
struct Hit {
    Price price;
    int id,kind,ordinal,from;
};
inline void append(Tape& t,Line a,int branch=-1,int rank=-1) {
    while(t.size()>=2&&!before(t.back().x,cross(t.back().a,a))) t.pop_back();
    auto p=t.empty()?Price{}:cross(t.back().a,a);
    t.push_back({a,p,branch,rank,0,{}});
}

class Jump {
    int d=0,D=0,cols=0;
    vector<int> offset;
    laminar::Bits data;
    laminar::Select C,H;
public:
    void make(int s,int l,int level,int stop,int j,const Tape& t) {
        d=stop-level;D=1<<d;
        assert(0<d&&D<=s);
        int n=int(t.size());
        cols=(n+D-1)/D;
        vector<int> count(2*D*cols),tag(n),slot(n),rank(n);
        offset.resize(2*D);
        int out=0;
        for(int w=1;w<2*D;++w) {
            offset[w]=out;
            int k=1<<laminar::log_floor(w);
            out+=(2*s/k+D-1)/D;
        }
        for(int i=0;i<n;++i) {
            int k=1<<(std::min(t[i].birth,stop)-level);
            int w=k+(t[i].a.first-l)/(s/k);
            assert(k<=w&&w<2*k);
            tag[i]=w;slot[i]=t[i].at[j];
            assert(0<=slot[i]&&slot[i]<2*s/k);
            int u=count[w*cols+i/D]++;
            data.append(w,d+1);data.append(u,d);data.append(slot[i]%D,d);
        }
        int p=0,cell=0;
        for(int& v:count) {
            C.mark(p+cell++);int a=v;v=p;p+=a;
        }
        assert(p==n);C.seal();
        for(int i=0;i<n;++i) rank[count[tag[i]*cols+i/D]++]=i;
        for(int r=0;r<n;++r) {
            int i=rank[r];
            if(r&&tag[i]==tag[rank[r-1]]) assert(slot[i]>slot[rank[r-1]]);
            H.mark(r+offset[tag[i]]+slot[i]/D);
        }
        H.seal();
    }
    std::pair<int,int> go(int id,int i) const {
        int p=i*(3*d+1);
        int w=data.get(p,d+1),u=data.get(p+d+1,d),low=data.get(p+2*d+1,d);
        int cell=w*cols+i/D;
        int r=C.select(cell)-cell+u;
        int q=(H.select(r)-r-offset[w])*D+low;
        int k=1<<laminar::log_floor(w);
        assert(k>1); // locally born candidates stop without jumping
        return {(id-1)*k+w,q};
    }
};

struct Node {
    int l=0,r=0,depth=0,peak=0;
    std::array<Tape,3> list;
    vector<int> birth_rank;
    laminar::Select pe,ss,left,right;
    Jump jump;
    vector<Hit> aug;
    vector<std::array<int,5>> rank;
    vector<int> sample;
};
class Index {
    friend class EpochIndex; // Access by ordinal and one fork search
    int z,N=1,H=0,base;
    bool high;
    vector<int> pow;
    vector<ll> value,mass;
    vector<int> pos;
    vector<Node> nodes;
    Line segment(int l,int r) const {return {pos[r]-pos[l],mass[r]-mass[l],l,r};}
    Line expanded(Line a) const {
        a.first=pos[a.first];a.last=pos[a.last];
        return a;
    }
    int target(int dep,int scale) const {
        return std::min(H,(dep/pow[scale]+1)*pow[scale]);
    }
    int order(int dep) const {
        if(dep==0) return int(pow.size())-1;
        int j=0;
        while(j+1<int(pow.size())&&dep%pow[j+1]==0) ++j;
        if(high&&j+1<int(pow.size())) ++j;
        return j;
    }
    void merge(int id) {
        auto& v=nodes[id];
        int l=v.l,r=v.r;
        if(l+1==r) {
            for(int f:{P,S,U}) append(v.list[f],segment(l,r));
            v.peak=l;
            return;
        }
        auto& a=nodes[id*2];auto& b=nodes[id*2+1];
        v.peak=value[a.peak]>=value[b.peak]?a.peak:b.peak;
        for(auto& q:b.list[P]) append(v.list[P],segment(l,q.a.last));
        for(auto& q:a.list[P]) append(v.list[P],q.a);
        for(auto& q:a.list[S]) append(v.list[S],segment(q.a.first,r));
        for(auto& q:b.list[S]) append(v.list[S],q.a);
        auto& sa=a.list[S];auto& pb=b.list[P];
        vector<Line> joint;
        int p=0,q=0;
        while(true) {
            joint.push_back(join(sa[p].a,pb[q].a));
            bool x=p+1==int(sa.size()),y=q+1==int(pb.size());
            if(x&&y) break;
            if(y||(!x&&before(sa[p+1].x,pb[q+1].x))) ++p;
            else if(x||before(pb[q+1].x,sa[p+1].x)) ++q;
            else {++p;++q;}
        }
        std::array<int,3> cur{};
        int counts[3]={int(a.list[U].size()),int(b.list[U].size()),int(joint.size())};
        auto item=[&](int f) {
            return f==2?joint[cur[f]]:nodes[id*2+f].list[U][cur[f]].a;
        };
        while(true) {
            int sel=-1;
            for(int f:{0,1,2}) if(cur[f]<counts[f]) {
                if(sel<0) sel=f;
                else {
                    auto x=item(f),y=item(sel);
                    if(x.length>y.length||
                      (x.length==y.length&&preferred(x,y,{0,1})==x)) sel=f;
                }
            }
            if(sel<0) break;
            Line x=item(sel);
            append(v.list[U],x,sel==2?-1:sel,cur[sel]);
            for(int f:{0,1,2}) if(cur[f]<counts[f]&&item(f).length==x.length) ++cur[f];
        }
    }
    void encode(int id) {
        auto& v=nodes[id];
        int l=v.l,r=v.r,s=r-l;
        for(int i=0;i<int(v.list[P].size());++i) v.pe.mark(i+r-v.list[P][i].a.last);
        for(int i=0;i<int(v.list[S].size());++i) v.ss.mark(i+v.list[S][i].a.first-l);
        v.pe.seal();v.ss.seal();
        auto& t=v.list[U];
        assert(t.size()<=std::size_t(2*s-1));
        v.birth_rank.push_back(0);
        std::array<int,2> next{};
        for(int i=0;i<int(t.size());++i) {
            auto& g=t[i];
            v.birth_rank.push_back(v.birth_rank.back());
            if(g.from==-1) {
                int j=v.birth_rank.back()++;
                v.left.mark(j+g.a.first-l);v.right.mark(j+r-g.a.last);
                g.birth=v.depth;
                g.at.assign(pow.size(),i);
                ++audit.born;
            } else {
                auto& w=nodes[2*id+g.from];
                auto& h=w.list[U][g.position];
                assert(g.position>=next[g.from]);
                audit.holes+=g.position-next[g.from];
                next[g.from]=g.position+1;
                g.birth=h.birth;
                for(int j=0;j<int(pow.size());++j) {
                    int d=target(v.depth,j);
                    if(d==v.depth+1) g.at.push_back(g.position);
                    else {
                        assert(d==target(v.depth+1,j));
                        g.at.push_back(h.at[j]);
                    }
                }
            }
        }
        v.left.seal();v.right.seal();
        if(s>1) {
            int j=order(v.depth);
            v.jump.make(s,l,v.depth,target(v.depth,j),j,t);
        }
        for(int f:{P,S,U}) for(int i=0;i<int(v.list[f].size());++i)
            assert(recover(id,f,i)==v.list[f][i].a);
    }
    Line recover(int id,int kind,int i) const {
        int jumps=0;
        while(true) {
            auto& v=nodes[id];
            if(kind==P) return segment(v.l,v.r+i-v.pe.select(i));
            if(kind==S) return segment(v.l+v.ss.select(i)-i,v.r);
            int k=v.birth_rank[i];
            if(v.birth_rank[i+1]!=k) {
                audit.max_steps=std::max(audit.max_steps,jumps);
                return segment(v.l+v.left.select(k)-k,v.r-v.right.select(k)+k);
            }
            auto [w,q]=v.jump.go(id,i);
            assert(w>id&&w<int(nodes.size()));
            id=w;i=q;++audit.jumps;++jumps;
        }
    }
    Price key(const Hit& h) const {
        int i=h.ordinal;
        if(!i) return {};
        return cross(recover(h.id,h.kind,i-1),recover(h.id,h.kind,i));
    }
    void merge_keys(int id) {
        auto& v=nodes[id];
        std::array<vector<Hit>,5> source;
        for(int f:{P,S,U}) for(int i=0;i<int(v.list[f].size());++i)
            source[f].push_back({v.list[f][i].x,id,f,i,f});
        if(v.r-v.l>1) for(int b:{0,1}) {
            auto& w=nodes[2*id+b];
            for(int i=0;i+1<int(w.aug.size());i+=2) {
                int j=nodes[w.aug[i].id].depth<=nodes[w.aug[i+1].id].depth?i:i+1;
                w.sample.push_back(j);
                auto h=w.aug[j];h.from=3+b;source[h.from].push_back(h);
            }
        }
        std::array<int,5> rank{};
        v.rank.push_back(rank);
        while(true) {
            int k=-1;
            for(int f=0;f<5;++f) if(rank[f]<int(source[f].size())&&
               (k<0||before(source[f][rank[f]].price,source[k][rank[k]].price))) k=f;
            if(k<0) break;
            auto h=source[k][rank[k]++];
            v.aug.push_back(h);v.rank.push_back(rank);
            auto u=key(h);
            assert(!before(u,h.price)&&!before(h.price,u));
            ++audit.keys;
        }
    }
    void build(int id,int l,int r,int depth) {
        auto& v=nodes[id];
        v.l=l;v.r=r;v.depth=depth;
        if(r-l>1) {
            build(2*id,l,(l+r)/2,depth+1);
            build(2*id+1,(l+r)/2,r,depth+1);
        }
        merge(id);encode(id);merge_keys(id);
    }
    int pred(int id,int lo,int hi,Price x) const {
        auto& u=nodes[id].aug;
        while(lo<hi) {
            int p=(lo+hi)/2;
            if(before(x,key(u[p]))) hi=p;else lo=p+1;
        }
        assert((!lo||!before(x,u[lo-1].price))&&(lo==int(u.size())||before(x,u[lo].price)));
        return lo;
    }
    Line single(int i,int p) const {return {1,value[i],p,p+1};}
    Summary solve(int id,int L,int R,int k,Price x) const {
        auto& v=nodes[id];
        if(L<=v.l&&v.r<=R) {
            Summary a{};
            for(int f:{P,S,U}) a[f]=expanded(recover(id,f,v.rank[k][f]-1));
            a[P]=preferred(a[P],single(v.l,pos[v.l]),x);
            a[S]=preferred(a[S],single(v.r-1,pos[v.r]-1),x);
            a[U]=preferred(a[U],single(v.peak,pos[v.peak]),x);
            a[T]=expanded(segment(v.l,v.r));
            return a;
        }
        Summary out{};bool first=true;
        for(int f:{0,1}) {
            int w=2*id+f;
            auto& c=nodes[w];
            if(L>=c.r||R<=c.l) continue;
            int hits=v.rank[k][3+f];
            int i=hits?c.sample[hits-1]+1:0;
            int t=pred(w,i,std::min(i+2,int(c.aug.size())),x);
            auto a=solve(w,L,R,t,x);
            out=first?a:combine(out,a,x);
            first=false;++audit.bridges;
        }
        assert(!first);return out;
    }
    Summary fragment(int i,int a,int b,Price x) const {
        Line total{b-a,value[i]*(b-a),a,b};
        if(value[i]*x.d>x.p) return {total,total,total,total};
        return {single(i,a),single(i,b-1),single(i,a),total};
    }
public:
    mutable Counters audit;
    Index(const vector<Run>& a,int B,bool fast):z(int(a.size())),base(B),high(fast) {
        assert(z>0&&z<=1000000&&base>=2&&base<=32);
        while(N<z) {N*=2;++H;}
        assert(N<=1000000);
        pow.push_back(1);
        while(pow.back()<H) pow.push_back(pow.back()*base);
        pos.push_back(0);mass.push_back(0);
        for(int i=0;i<N;++i) {
            auto g=i<z?a[i]:Run{1,0};
            assert(g.length>0&&g.length<=1000000-pos.back());
            assert(-1000000<=g.value&&g.value<=1000000);
            pos.push_back(pos.back()+int(g.length));
            mass.push_back(mass.back()+g.length*g.value);
            value.push_back(g.value);
        }
        nodes.resize(2*N);
        build(1,0,N,0);
    }
    vector<Price> keys() const {
        vector<Price> out;
        for(auto& v:nodes) for(auto& t:v.list) for(auto& a:t) if(a.x.d) out.push_back(a.x);
        std::sort(out.begin(),out.end(),before);
        auto same=[](Price x,Price y){return !before(x,y)&&!before(y,x);};
        out.erase(std::unique(out.begin(),out.end(),same),out.end());
        return out;
    }
    Summary query(int l,int r,Price x) const {
        assert(0<=l&&l<r&&r<=pos[z]&&0<x.d&&x.d<=2000000);
        assert(-4000000000000LL<=x.p&&x.p<=4000000000000LL);
        int i=int(std::upper_bound(pos.begin(),pos.end(),l)-pos.begin())-1;
        int j=int(std::upper_bound(pos.begin(),pos.end(),r-1)-pos.begin())-1;
        if(i==j) {++audit.same;return fragment(i,l,r,x);}
        Summary ans{};bool first=true;
        auto consume=[&](Summary a) {ans=first?a:combine(ans,a,x);first=false;};
        if(l!=pos[i]) {
            consume(fragment(i,l,pos[i+1],x));++i;++audit.partial;
        }
        int end=r==pos[j+1]?j+1:j;
        if(i<end) consume(solve(1,i,end,pred(1,0,int(nodes[1].aug.size()),x),x));
        if(end==j) {consume(fragment(j,pos[j],r,x));++audit.partial;}
        assert(!first);
        return ans;
    }
};
} // namespace rle
#endif
