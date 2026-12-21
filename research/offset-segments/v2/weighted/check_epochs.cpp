// Semantic checker for the epoch decomposition. Full-width oracle arrays, not packed memory.
#include "epochs.hpp"
#include <iostream>
#include <random>
using namespace std;
using namespace weighted;
using namespace peaks;
struct Counts {
    ll cases=0,prices=0,queries=0,complete=0,records=0,crossing=0,pairs=0;
    ll need_extra=0,need_complete=0,need_inner=0,reverse=0,repeated=0;
    int peakpairs=0;
} stats;

void check(vector<Run> a,vector<int> boundary,bool mirror,bool full) {
    ++stats.cases;
    int s=int(a.size()),D=int(boundary.size())-1;
    vector<int> color(s);
    for(int j=0;j<D;++j)
        for(int i=boundary[j];i<boundary[j+1];++i) color[i]=j;
    vector<ll> x(s+1),y(s+1);
    for(int i=0;i<s;++i) {
        x[i+1]=x[i]+a[i].length;
        y[i+1]=y[i]+a[i].value*a[i].length;
    }
    auto line=[&](int i,int j) {
        assert(0<=i&&i<j&&j<=s);
        return Line{x[j]-x[i],y[j]-y[i],mirror?s-j:i,mirror?s-i:j};
    };
    auto raw=complete_peaks(a);
    stats.records+=raw.size();
    assert(int(raw.size())<=2*s);
    for(auto [i,j]:raw) for(auto [l,r]:raw) assert(!(i<l&&l<j&&j<r));
    vector<pair<int,int>> want;
    for(auto ij:raw) if(color[ij.first]!=color[ij.second-1]) want.push_back(ij);
    sort(want.begin(),want.end(),[&](auto u,auto v) {
        if(color[u.second-1]!=color[v.second-1]) return color[u.second-1]<color[v.second-1];
        return u.first!=v.first?u.first<v.first:u.second>v.second;
    });
    auto last=unique(want.begin(),want.end());
    stats.repeated+=want.end()-last;
    want.erase(last,want.end());
    Crossing coded(s,D,boundary,raw);
    assert(coded.groups()<=max(0,2*D-3));
    assert(coded.size()==int(want.size()));
    stats.crossing+=coded.size(); stats.pairs+=coded.groups();
    stats.peakpairs=max(stats.peakpairs,coded.groups());
    vector<pair<int,int>> decoded;
    for(int k=0;k<coded.size();++k) {
        auto [i,j]=coded.at(k);
        assert(want[k]==make_pair(i,j));
        if(k>0&&color[j-1]==color[want[k-1].second-1])
            assert(line(i,j).length<line(want[k-1].first,want[k-1].second).length);
        decoded.push_back({i,j});
    }
    vector<Price> keys{{-100000,1},{100000,1}};
    vector<Line> lines;
    for(int i=0;i<s;++i) for(int j=i+1;j<=s;++j) {
        Line v=line(i,j);
        keys.push_back({v.mass,v.length});
        if(full) for(auto z:lines) if(z.length!=v.length) keys.push_back(cross(z,v));
        lines.push_back(v);
    }
    sort(keys.begin(),keys.end(),earlier);
    keys.erase(unique(keys.begin(),keys.end(),[](Price t,Price u) {
        return !earlier(t,u)&&!earlier(u,t);
    }),keys.end());
    int n=int(keys.size());
    for(int i=1;i<n;++i) keys.push_back({keys[i-1].p+keys[i].p,keys[i-1].d+keys[i].d});
    for(Price t:keys) {
        ++stats.prices;
        vector<ll> F(s+1);
        for(int i=0;i<=s;++i) F[i]=y[i]*t.d-x[i]*t.p;
        int head=0,peak=0;
        for(int j=1;j<=s+1;++j) {
            if(j==s+1||F[j]<=F[head]) {
                if(peak>head) {
                    ++stats.complete;
                    assert(find(raw.begin(),raw.end(),make_pair(head,peak))!=raw.end());
                }
                head=peak=j;
            } else if(F[j]>F[peak]) peak=j;
        }
        // Zero-length sentinel beats every nonpositive interval. Expanded
        // singleton correction, when needed, is independent (see check_rle).
        Line inner{},brute{},past{};
        for(int j=0;j<D;++j) {
            int k=boundary[j+1];
            for(int r=boundary[j]+1;r<=k;++r) for(int l=0;l<r;++l) {
                Line v=line(l,r);
                if(l>=boundary[j]) inner=preferred(v,inner,t);
                brute=preferred(v,brute,t);
            }
            for(auto [l,r]:decoded) if(color[r-1]==j) past=preferred(line(l,r),past,t);
            int start=0;
            for(int i=1;i<k;++i) if(F[i]<=F[start]) start=i;
            int cut=boundary[color[start]+1];
            Line tail{};
            if(cut<k) {
                int best=cut+1;
                for(int i=cut+2;i<=k;++i) if(F[i]>F[best]) best=i;
                tail=line(start,best);
            }
            auto join=[&](Line a,Line b){return preferred(a,b,t);};
            Line all=join(join(inner,past),tail);
            ++stats.queries;stats.reverse+=mirror;
            assert(all==brute);
            stats.need_extra+=!(join(inner,past)==brute);
            stats.need_complete+=!(join(inner,tail)==brute);
            stats.need_inner+=!(join(past,join(tail,Line{}))==brute);
        }
    }
}

void both(vector<Run> a,vector<int> b,bool full) {
    check(a,b,false,full);
    reverse(a.begin(),a.end());
    reverse(b.begin(),b.end());
    for(int& v:b) v=int(a.size())-v;
    check(a,b,true,full);
}
int main() {
    mt19937 gen(3448721);
    int count=1;
    for(int s=1;s<=6;++s) {
        count*=3;
        for(int v=0;v<count;++v) {
            vector<Run> a;vector<int> b{0};
            int n=v;
            for(int i=0;i<s;++i,n/=3) {
                a.push_back({1+ll(gen()%7),n%3-1});
                if(i+1==s||gen()%2) b.push_back(i+1);
            }
            both(a,b,true);
            for(auto& q:a) q.length=1;
            b.resize(s+1);
            for(int i=0;i<=s;++i) b[i]=i;
            both(a,b,false);
        }
    }
    for(int z=0;z<420;++z) {
        int s=7+gen()%12;
        vector<Run> a;vector<int> b{0};
        for(int i=0;i<s;++i) {
            a.push_back({1+ll(gen()%40),ll(gen()%17)-8});
            if(i+1==s||gen()%3==0) b.push_back(i+1);
        }
        both(a,b,z<15&&s<=10);
    }
    for(int t=0;t<6;++t) {
        vector<Run> a;vector<int> b{0};
        for(int i=0;i<42;++i) {
            a.push_back({1+i%3,t<2?t==0?i:-i:t==2?7:t==3?i%2:i%3?0:t==4?i:-i});
            if((i+1)%3==0) b.push_back(i+1);
        }
        both(a,b,false);
    }
    assert(stats.need_extra&&stats.need_complete&&stats.need_inner);
    cout<<"cases="<<stats.cases<<" records="<<stats.records<<" crossing="<<stats.crossing
        <<" repeated="<<stats.repeated<<" pairs="<<stats.pairs<<" maxpairs="<<stats.peakpairs
        <<"\nprices="<<stats.prices<<" complete="<<stats.complete<<" queries="<<stats.queries
        <<" reverse="<<stats.reverse<<" need_tail="<<stats.need_extra
        <<" need_complete="<<stats.need_complete<<" need_inner="<<stats.need_inner<<'\n';
}
