// Weighted positive offset maximum-sum segments. Positive scores only.
// ISO C++17; bounded exact signed int64 version of the algebraic algorithm.
#ifndef WPOMSS_HPP
#define WPOMSS_HPP
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <utility>
#include <vector>

namespace weighted {
using ll=std::int64_t;
struct Run {ll length,value;};
struct Price {ll p,d;};
inline bool earlier(Price a,Price b) {return a.p*b.d<b.p*a.d;}
struct Line {
    ll length=0,mass=0;
    int first=0,last=0;
    bool operator==(const Line& h) const {
        return length==h.length&&mass==h.mass&&first==h.first&&last==h.last;
    }
};
inline ll score(Line a,Price t) {return a.mass*t.d-a.length*t.p;}
inline Line preferred(Line a,Line b,Price t) {
    ll x=score(a,t),y=score(b,t);
    if(x!=y) return x>y?a:b;
    if(a.length!=b.length) return a.length<b.length?a:b;
    return a.first<=b.first?a:b;
}
inline Price cross(Line a,Line b) {
    if(a.length<b.length) std::swap(a,b);
    assert(a.length>b.length);
    return {a.mass-b.mass,a.length-b.length};
}

// Deterministic median of medians; the only sort here is on bounded groups.
template<class T,class Less>
T select_key(std::vector<T> a,int k,Less less) {
    assert(k>=0&&k<int(a.size()));
    for(;;) {
        int n=int(a.size());
        if(n<=16) {std::sort(a.begin(),a.end(),less);return a[k];}
        std::vector<T> groups;
        for(int i=0;i<n;i+=5) {
            int r=std::min(n,i+5);
            std::sort(a.begin()+i,a.begin()+r,less);
            groups.push_back(a[(i+r)/2]);
        }
        int p=int(groups.size()/2);
        T m=select_key(std::move(groups),p,less);
        int l=0,r=0;
        for(auto g:a) {l+=less(g,m);r+=less(m,g);}
        if(l<=k&&k<n-r) return m;
        bool left=k<l;
        if(!left) k-=n-r;
        int out=0;
        for(auto g:a) if(left?less(g,m):less(m,g)) a[out++]=g;
        a.resize(out);
    }
}

class Index {
    struct Node {
        int small=-1,large=-1;
        Price separator{};
        std::vector<Line> block;
    };
    std::vector<Node> tree;
    int t,rounds=0;

    static std::vector<Line> pulses(const std::vector<Run>& a) {
        int n=int(a.size());
        assert(n>0&&n<=1000000);
        std::vector<ll> w(n+1),b(n+1);
        for(int i=1;i<=n;++i) {
            auto g=a[i-1];
            assert(g.length>0&&g.length<=1000000-w[i-1]);
            assert(-1000000<=g.value&&g.value<=1000000);
            w[i]=w[i-1]+g.length;b[i]=b[i-1]+g.value*g.length;
        }
        auto edge=[&](int i,int j)->Price{return {b[j]-b[i],w[j]-w[i]};};
        std::vector<Price> h(n+1);
        std::vector<int> st;
        st.push_back(0);
        for(int j=1;j<n;++j) {
            while(st.size()>1&&!earlier(edge(st[st.size()-2],st.back()),
                                        edge(st.back(),j))) st.pop_back();
            h[j]=edge(st.back(),j);st.push_back(j);
        }
        st.clear();st.push_back(n);
        for(int i=n-1;i>0;--i) {
            while(st.size()>1&&!earlier(edge(st.back(),st[st.size()-2]),
                                        edge(i,st.back()))) st.pop_back();
            Price r=edge(i,st.back());
            if(earlier(r,h[i])) h[i]=r;
            st.push_back(i);
        }
        std::vector<Line> out(1); // empty answer wins zero ties
        auto emit=[&](int i,int j) {
            out.push_back({w[j]-w[i],b[j]-b[i],i,j});
        };
        for(int i=0;i<n;++i) emit(i,i+1);
        st.clear();st.push_back(n);
        for(int i=n-1;i>=0;--i) {
            while(st.size()>1&&(!i||!earlier(h[st.back()],h[i]))) {
                st.pop_back();emit(i,st.back());
            }
            st.push_back(i);
        }
        assert(int(out.size())==2*n);
        return out;
    }
    static Line top(const std::vector<Line>& a,Price p) {
        Line z=a.front();
        for(auto g:a) z=preferred(z,g,p);
        return z;
    }
    // A uses strictly shorter lengths than B. Pair *within* a side.
    Price bridge(std::vector<Line> a,std::vector<Line> b) {
        while(a.size()>1||b.size()>1) {
            ++rounds;
            std::vector<Price> slopes;
            auto pair_up=[&](const std::vector<Line>& v) {
                for(int i=1;i<int(v.size());i+=2)
                    if(v[i].length!=v[i-1].length) slopes.push_back(cross(v[i],v[i-1]));
            };
            pair_up(a);pair_up(b);
            Price pivot{};
            bool right=false;
            if(!slopes.empty()) {
                int k=int(slopes.size()/2);
                pivot=select_key(std::move(slopes),k,earlier);
                ll x=score(top(a,pivot),pivot),y=score(top(b,pivot),pivot);
                if(x==y) return pivot;
                right=y>x;
            }
            auto shrink=[&](std::vector<Line>& v) {
                int n=int(v.size()),l=0;
                for(int i=1;i<n;i+=2) {
                    Line p=v[i-1],q=v[i];
                    if(p.length==q.length) v[l++]=preferred(p,q,{0,1});
                    else {
                        if(p.length>q.length) std::swap(p,q);
                        Price y=cross(p,q);
                        if(right&&!earlier(pivot,y)) v[l++]=p;
                        else if(!right&&!earlier(y,pivot)) v[l++]=q;
                        else {v[l++]=p;v[l++]=q;}
                    }
                }
                if(n%2) v[l++]=v.back();
                assert(l>0);v.resize(l);
            };
            int before=int(a.size()+b.size());
            shrink(a);shrink(b);
            assert(int(a.size()+b.size())<before);
        }
        return cross(a.front(),b.front());
    }
    int build(std::vector<Line> v) {
        int j=int(tree.size());
        tree.emplace_back();
        int n=int(v.size());
        if(n<=t) {tree[j].block=std::move(v);return j;}
        std::vector<ll> lengths;
        for(auto g:v) lengths.push_back(g.length);
        ll m=select_key(std::move(lengths),n/2,[](ll x,ll y){return x<y;});
        std::vector<Line> a,b;
        Line eq{};
        bool have=false;
        for(auto g:v) {
            if(g.length<m) a.push_back(g);
            else if(g.length>m) b.push_back(g);
            else {eq=have?preferred(eq,g,{0,1}):g;have=true;}
        }
        assert(have);
        if(a.empty()&&b.empty()) {tree[j].block={eq};return j;}
        if(a.size()<b.size()) a.push_back(eq);else b.push_back(eq);
        assert(!a.empty()&&!b.empty());
        auto x=bridge(a,b);
        int small=build(std::move(a)),large=build(std::move(b));
        tree[j].small=small;tree[j].large=large;tree[j].separator=x;
        return j;
    }
public:
    // Includes the empty line. Also used by the signed-sector profile.
    static std::vector<Line> candidates(const std::vector<Run>& a) {
        return pulses(a);
    }
    explicit Index(const std::vector<Run>& a,int cap=1):t(cap) {
        assert(t>=1);build(pulses(a));
    }
    int nodes() const {return int(tree.size());}
    int passes() const {return rounds;}
    Line query(Price x) const {
        assert(x.d>0&&x.d<=2000000&&x.p>=0&&x.p<=4000000000000LL);
        int i=0;
        while(tree[i].small!=-1) {
            auto& v=tree[i];
            i=earlier(x,v.separator)?v.large:v.small;
        }
        return top(tree[i].block,x);
    }
};
} // namespace weighted
#endif
