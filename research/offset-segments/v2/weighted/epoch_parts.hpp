// Finite signed-rank, admission sweep and event cascade primitives for the epoch decomposition.
// Audit version: retained catalogs and explicit FC origins, not the space theorem.
#ifndef EPOCH_PARTS_HPP
#define EPOCH_PARTS_HPP
#include "epochs.hpp"
#include "rle_index.hpp"
#include <iterator>
#include <memory>
namespace epoch_parts {
using std::vector;
using weighted::ll;
using weighted::Line;
using weighted::Price;
using weighted::preferred;
using weighted::cross;
using peaks::before;
constexpr Price neg{-1,0},pos{1,0};
inline bool equal(Price a,Price b) {return !before(a,b)&&!before(b,a);}
struct Audit {
    ll events=0,batches=0,prefix=0,suffix=0,forks=0,tail=0,steps=0;
    ll implicit=0,admitted=0,crossing=0,shrink=0,partial=0,same=0;
    int maxfork=0,maxdepth=0;
};

// Fixed integer universe van Emde Boas tree. Insertions are of absent
// keys, erasures of present ones; lookup is a strict neighbor search.
class RankSet {
    struct Node {int a=-1,b=-1,k=0,summary=-1,first=-1;};
    vector<Node> tree;
    void init(int id,int h) {
        if(h<=1) return;
        int k=h/2,n=1<<(h-k),t=int(tree.size());
        tree[id].k=k;tree[id].summary=t;tree[id].first=t+1;
        tree.resize(t+1+n);
        init(t,h-k);
        for(int i=1;i<=n;++i) init(t+i,k);
    }
    void insert(int id,int x) {
        auto& v=tree[id];
        if(v.a<0) {v.a=v.b=x;return;}
        if(x<v.a) std::swap(x,v.a);
        v.b=std::max(v.b,x);
        if(!v.k) return;
        int h=x>>v.k,c=v.first+h;
        if(tree[c].a<0) insert(v.summary,h);
        insert(c,x-(h<<v.k));
    }
    void remove(int id,int x) {
        auto& v=tree[id];
        if(v.a==v.b) {assert(x==v.a);v.a=v.b=-1;return;}
        if(!v.k) {v.a=v.b=1-x;return;}
        if(v.a==x) {
            int h=tree[v.summary].a;
            v.a=x=(h<<v.k)+tree[v.first+h].a;
        }
        int h=x>>v.k,c=v.first+h;
        remove(c,x-(h<<v.k));
        if(tree[c].a<0) remove(v.summary,h);
        if(v.b==x) {
            int j=tree[v.summary].b;
            v.b=j<0?v.a:(j<<v.k)+tree[v.first+j].b;
        }
    }
    int near(int id,int x,bool up) const {
        auto& v=tree[id];
        if(v.a<0||(up?x>=v.b:x<=v.a)) return -1;
        if(up?x<v.a:x>v.b) return up?v.a:v.b;
        if(!v.k) return up?v.b:v.a;
        int h=x>>v.k,c=v.first+h,l=x-(h<<v.k);
        if(tree[c].a>=0&&(up?tree[c].b>l:tree[c].a<l))
            return (h<<v.k)+near(c,l,up);
        int j=near(v.summary,h,up);
        if(j<0) return up?-1:v.a;
        auto& w=tree[v.first+j];
        return (j<<v.k)+(up?w.a:w.b);
    }
public:
    explicit RankSet(int n):tree(1) {
        int h=1;while((1<<h)<n) ++h;
        init(0,h);
    }
    void add(int i) {insert(0,i);}
    void erase(int i) {remove(0,i);}
    int less(int i) const {return near(0,i,false);}
    int more(int i) const {return near(0,i,true);}
};

// Smaller rank = longer line. Return the winning interval at insertion;
// a line with an empty interval can never come back.
class LiveHull {
    RankSet ranks;
    vector<Line> line;
    vector<unsigned char> live;
    void drop(int i) {ranks.erase(i);live[i]=0;}
public:
    explicit LiveHull(int n):ranks(n),line(n),live(n) {}
    std::pair<Price,Price> enter(int i,Line a) {
        if(live[i]) {
            if(preferred(line[i],a,{0,1})==line[i]) return {pos,neg};
            drop(i);
        }
        int l=ranks.less(i),r=ranks.more(i);
        if(l>=0&&r>=0&&!before(cross(line[l],a),cross(a,line[r]))) return {pos,neg};
        while(l>=0) {
            int h=ranks.less(l);
            if(h<0||before(cross(line[h],line[l]),cross(line[l],a))) break;
            drop(l);l=h;
        }
        while(r>=0) {
            int h=ranks.more(r);
            if(h<0||before(cross(a,line[r]),cross(line[r],line[h]))) break;
            drop(r);r=h;
        }
        line[i]=a;live[i]=1;ranks.add(i);
        return {l<0?neg:cross(line[l],a),r<0?pos:cross(a,line[r])};
    }
};

class Rank {
    laminar::Bits data;
    vector<int> sums;
    int count=0;
public:
    void put(bool bit) {
        if(data.size()%64==0) sums.push_back(count);
        data.append(bit,1);count+=bit;
    }
    int rank(int i) const {
        assert(0<=i&&i<=data.size());
        if(i==data.size()) return count;
        return sums[i/64]+laminar::ones(data.block(i/64)&((laminar::u64(1)<<(i%64))-1));
    }
    bool bit(int i) const {return data.get(i,1)!=0;}
};
struct Symbol {int color;bool plus;};
class Wave {
    struct Node {Rank left,positive;};
    vector<Node> tree;
    int D=0;
    void build(int id,int l,int r,const vector<Symbol>& v) {
        int m=(l+r)/2;
        vector<Symbol> a,b;
        for(auto g:v) {
            tree[id].positive.put(g.plus);
            if(r-l>1) {
                tree[id].left.put(g.color<m);
                (g.color<m?a:b).push_back(g);
            }
        }
        if(l+1<r) {build(id*2,l,m,a);build(id*2+1,m,r,b);}
    }
    std::pair<int,int> latest(int id,int l,int r,int n,int limit) const {
        auto& w=tree[id];
        int active=2*w.positive.rank(n)-n;
        assert(active>=0);
        if(l>=limit||!active) return {-1,-1};
        if(l+1==r) {assert(n%2&&active==1);return {l,n/2};}
        int m=(l+r)/2,t=w.left.rank(n);
        auto p=latest(id*2+1,m,r,n-t,limit);
        return p.first>=0?p:latest(id*2,l,m,t,limit);
    }
public:
    void make(int d,const vector<Symbol>& v) {
        D=d;tree.resize(2*D);build(1,0,D,v);
    }
    int count(int n,int color) const {
        int id=1;
        for(int bit=D/2;bit;bit/=2) {
            int q=tree[id].left.rank(n);
            id*=2;
            if(color&bit) {++id;n-=q;} else n=q;
        }
        return n;
    }
    std::pair<int,int> locate(int j) const {
        int id=1;
        while(id<D) {
            int q=tree[id].left.rank(j);
            if(tree[id].left.bit(j)) {id*=2;j=q;}
            else {id=id*2+1;j-=q;}
        }
        return {id-D,j};
    }
    std::pair<int,int> find(int n,int limit) const {
        auto p=latest(1,0,D,n,limit);
        assert(p.first>=0);return p;
    }
};

template<class T,class Less>
vector<T> multi(vector<vector<T>> v,Less less) {
    for(int q=1;q<int(v.size());q*=2) {
        for(int i=0;i+q<int(v.size());i+=2*q) {
            auto& a=v[i];auto& b=v[i+q];vector<T> tmp;
            tmp.reserve(a.size()+b.size());
            std::merge(a.begin(),a.end(),b.begin(),b.end(),std::back_inserter(tmp),less);
            a.swap(tmp);vector<T>().swap(b);
        }
    }
    return v.empty()?vector<T>{}:std::move(v[0]);
}

struct Sender {
    Rank source;
    laminar::Select select[2];
    void save(const rle::Record& t) {
        assert(t.from==0||t.from==1);
        source.put(t.from==1);select[t.from].mark(t.position);
    }
    void seal() {for(auto& x:select) x.seal();}
    std::pair<int,int> get(int i) const {
        int f=int(source.bit(i)),q=source.rank(i);
        return {f,select[f].select(f?q:i-q)};
    }
};
struct Event {Price x;int color;bool plus;};
struct Signed {
    vector<Sender> send;
    vector<Event> e;
    Rank group;
    laminar::Select batch;
    Wave wave;
    void make(const vector<rle::Tape>& a,Audit& stats) {
        int D=int(a.size());
        struct Tag {ll length;int color,slot;};
        vector<vector<Tag>> lists(D);
        vector<vector<int>> idx(D);
        for(int j=0;j<D;++j) {
            idx[j].resize(a[j].size());
            for(int i=0;i<int(a[j].size());++i) lists[j].push_back({a[j][i].a.length,j,i});
        }
        auto by_length=multi(std::move(lists),[](auto u,auto v){return u.length>v.length;});
        ll last=-1;int n=0;
        for(auto u:by_length) {
            if(u.length!=last) {last=u.length;++n;}
            idx[u.color][u.slot]=n-1;
        }
        LiveHull hull(n);
        send.resize(D);
        vector<vector<Event>> local(D);
        for(int j=0;j<D;++j) {
            auto& t=a[j];Price stop=neg;
            for(int i=0;i<int(t.size());++i) {
                auto [l,r]=hull.enter(idx[j][i],t[i].a);
                auto L=i?t[i].x:neg,R=i+1<int(t.size())?t[i+1].x:pos;
                if(before(l,L)) l=L;
                if(before(R,r)) r=R;
                if(!before(l,r)) continue;
                stats.shrink+=before(L,l)||before(r,R);
                assert(!before(l,stop));stop=r;
                send[j].save(t[i]);++stats.admitted;
                local[j].push_back({l,j,true});local[j].push_back({r,j,false});
            }
            send[j].seal();
        }
        e=multi(std::move(local),[](Event a,Event b) {
            if(!equal(a.x,b.x)) return before(a.x,b.x);
            return a.plus<b.plus;
        });
        vector<Symbol> symbols;
        for(int i=0;i<int(e.size());++i) {
            bool start=!i||!equal(e[i-1].x,e[i].x);
            group.put(start);
            if(start) {
                batch.mark(i);
                if(e[i].x.d&&i+1<int(e.size())&&equal(e[i].x,e[i+1].x)) ++stats.batches;
            }
            symbols.push_back({e[i].color,e[i].plus});
        }
        batch.mark(int(e.size()));batch.seal();
        wave.make(D,symbols);stats.events+=e.size();
    }
    template<class Get>
    Line winner(int rank,int limit,Get get) const {
        auto [c,i]=wave.find(rank,limit);
        auto [t,j]=send[c].get(i);return get(c,t,j);
    }
    template<class Get>
    Price key(int j,Get get) const {
        auto [c,i]=wave.locate(j);
        int g=group.rank(j+1)-1;
        int p=batch.select(g+i%2);
        if(!p) return neg;
        if(p==int(e.size())) return pos;
        auto [f,h]=send[c].get(i/2);
        Line u=get(c,f,h),v=winner(p,c+1,get);
        return cross(u,v);
    }
};

struct Entry {Price x;int origin,kind,slot,route;};
struct Cascade {
    Rank local[2];
    vector<Entry> a;
    laminar::Select sample;
    Wave wave;
    void make(vector<vector<Entry>> v,const vector<Cascade*>& children) {
        int D=int(children.size());v.resize(D+2);
        for(int j=0;j<D;++j) {
            auto& c=*children[j];
            for(int i=0;i+1<int(c.a.size());i+=2) {
                int k=c.a[i].origin<=c.a[i+1].origin?i:i+1;
                c.sample.mark(k);
                auto q=c.a[k];q.route=2+j;v[2+j].push_back(q);
            }
            c.sample.seal();
        }
        a=multi(std::move(v),[](auto& x,auto& y){return before(x.x,y.x);});
        vector<Symbol> promoted;
        for(auto& q:a) {
            for(int j=0;j<2;++j) local[j].put(q.route==j);
            if(q.route>=2) promoted.push_back({q.route-2,true});
        }
        if(D) wave.make(D,promoted);
    }
    int root(Price x) const {
        int l=0,r=int(a.size());
        while(l<r) {
            int m=(l+r)/2;
            if(before(x,a[m].x)) r=m;else l=m+1;
        }
        return l;
    }
    template<class Key>
    int go(const Cascade& child,int p,int j,Price x,Key key) const {
        int n=p-local[0].rank(p)-local[1].rank(p);
        int q=wave.count(n,j);
        int r=q?child.sample.select(q-1)+1:0;
        for(int t=0;t<2&&r<int(child.a.size());++t) {
            if(before(x,key(child.a[r]))) break;
            ++r;
        }
        assert((!r||!before(x,child.a[r-1].x))&&
               (r==int(child.a.size())||before(x,child.a[r].x)));
        return r;
    }
};
} // namespace epoch_parts
#endif
