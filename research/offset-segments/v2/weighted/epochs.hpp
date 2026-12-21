// Complete running-minimum epochs; see the epoch decomposition. ISO C++17.
// Small bounded signed int64 version. Assume s<=10^6, total width<=10^6,
// |value|<=10^6. Decode tapes use explicit rank/select audit arrays.
#ifndef EPOCHS_HPP
#define EPOCHS_HPP
#include "wpomss.hpp"
namespace peaks {
using weighted::ll;
using weighted::Run;
using weighted::Price;
using Edge=std::pair<int,int>;
inline bool before(Price a,Price b) {
    if(!a.d&&!b.d) return a.p<b.p;
    return weighted::earlier(a,b);
}

// Coordinates [i,j) are local run indices. Repetitions are allowed.
inline std::vector<Edge> complete_peaks(const std::vector<Run>& a) {
    int s=int(a.size()); assert(s>0);
    std::vector<ll> x(s+1),y(s+1);
    auto slope=[&](int i,int j) {
        assert(i<j); return Price{y[j]-y[i],x[j]-x[i]};
    };
    constexpr Price minus{-1,0},plus{1,0};
    std::vector<Price> death(2*s+1,plus),birth(2*s+1,minus);
    std::vector<int> st{0},lc(2*s+1),rc(2*s+1);
    // Split at j iff alpha >= max_{i<j} slope(i,j).
    for(int j=1;j<=s;++j) {
        x[j]=x[j-1]+a[j-1].length;
        y[j]=y[j-1]+a[j-1].value*a[j-1].length;
        while(st.size()>1&&!before(slope(st[st.size()-2],st.back()),slope(st.back(),j)))
            st.pop_back();
        death[s+j]=slope(st.back(),j);
        st.push_back(j);
    }
    st.clear();
    // Leaves are vertices 0..s; internal node s+j cuts before vertex j.
    for(int j=1;j<=s;++j) {
        int p=s+j;
        lc[p]=j-1;rc[p]=j;
        while(!st.empty()&&before(death[p],death[st.back()])) {
            lc[p]=st.back();st.pop_back();
        }
        if(!st.empty()) rc[st.back()]=p;
        st.push_back(p);
    }
    std::vector<int> order{st.front()};
    for(int i=0;i<int(order.size());++i) {
        int p=order[i];
        if(p<=s) continue;
        for(int q:{lc[p],rc[p]}) {
            birth[q]=death[p];order.push_back(q);
        }
    }
    assert(int(order.size())==2*s+1);
    struct Chain {int left,first,last;};
    std::vector<Chain> f(2*s+1);
    std::vector<int> prev(s+1,-1),next(s+1,-1);
    std::vector<Edge> result;
    for(auto it=order.rbegin();it!=order.rend();++it) {
        int p=*it;
        if(p<=s) {f[p]={p,p,p};continue;}
        // Larger indices win at low prices. Join the right chain first.
        Chain r=f[rc[p]],l=f[lc[p]];
        while(true) {
            int b=r.last,c=l.first,h=prev[b],k=next[c];
            Price bridge=slope(c,b);
            if(h>=0&&!before(slope(b,h),bridge)) {
                r.last=h;next[h]=-1;
            } else if(k>=0&&!before(bridge,slope(k,c))) {
                l.first=k;prev[k]=-1;
            } else {
                next[b]=c;prev[c]=b;break;
            }
        }
        Chain w{l.left,r.first,l.last};
        Price end=death[p];
        for(;;) {
            int b=w.last,h=prev[b];
            Price beg=h<0?minus:slope(b,h);
            if(b>w.left&&before(beg,end)&&before(birth[p],end))
                result.emplace_back(w.left,b);
            if(h<0||before(beg,birth[p])) break;
            if(before(beg,end)) end=beg;
            w.last=h;next[h]=-1;
        }
        f[p]=w;
    }
    return result;
}

// Counting sort by endpoint. Indexing the unary 1-positions directly is
// an audit convenience; the proof uses succinct select instead.
struct Tape {
    std::vector<int> one;
    void append(int v) {
        assert(one.empty()||one.back()-int(one.size())+1<=v);
        one.push_back(int(one.size())+v);
    }
    int get(int i) const {return one[i]-i;}
};
class Crossing {
    Tape start,end;
    std::vector<int> at_group,group_first,source_first;
    template<class Key>
    static void sort_by(std::vector<Edge>& v,int n,Key key) {
        std::vector<int> cnt(n+1);
        for(auto e:v) ++cnt[key(e)+1];
        for(int i=1;i<=n;++i) cnt[i]+=cnt[i-1];
        std::vector<Edge> out(v.size());
        for(auto e:v) out[cnt[key(e)]++]=e;
        v.swap(out);
    }
public:
    Crossing(int s,int D,const std::vector<int>& cuts,std::vector<Edge> v) {
        std::vector<int> color(s);
        for(int j=0;j<D;++j) for(int i=cuts[j];i<cuts[j+1];++i) color[i]=j;
        auto src=[&](Edge e){return color[e.first];};
        auto dst=[&](Edge e){return color[e.second-1];};
        v.erase(std::remove_if(v.begin(),v.end(),[&](Edge e){return src(e)==dst(e);}),v.end());
        sort_by(v,s, [s](Edge e){return s-e.second;});
        sort_by(v,s, [](Edge e){return e.first;});
        v.erase(std::unique(v.begin(),v.end()),v.end());
        sort_by(v,D,dst);
        std::vector<std::vector<int>> rows(D);
        for(int i=0;i<int(v.size());++i) {
            auto e=v[i];int p=src(e),j=dst(e);
            if(!i||p!=src(v[i-1])||j!=dst(v[i-1])) {
                rows[p].push_back(groups());
                group_first.push_back(i);source_first.push_back(-1);
            }
            at_group.push_back(groups()-1);
            // Within j store increasing distances to the right boundary.
            end.append(cuts[j]+(cuts[j+1]-e.second));
        }
        for(int p=0;p<D;++p) {
            for(auto it=rows[p].rbegin();it!=rows[p].rend();++it) {
                int k=*it;source_first[k]=int(start.one.size());
                int stop=k+1<groups()?group_first[k+1]:int(v.size());
                for(int i=group_first[k];i<stop;++i) start.append(v[i].first);
            }
        }
        // Keep only group data in the theorem; expand per-occurrence
        // offsets here to cross-check the select-based mapping independently.
        for(int j=0;j<D;++j) reflection.push_back(cuts[j]+cuts[j+1]);
        for(auto e:v) colors.push_back(dst(e));
    }
    int groups() const {return int(group_first.size());}
    int size() const {return int(at_group.size());}
    Edge at(int i) const {
        int k=at_group[i];
        return {start.get(source_first[k]+i-group_first[k]),reflection[colors[i]]-end.get(i)};
    }
private:
    std::vector<int> reflection,colors;
};
} // namespace peaks
#endif
