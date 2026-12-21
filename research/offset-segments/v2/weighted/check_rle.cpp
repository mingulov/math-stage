// End-to-end audit of RLE range maxima and the two jump schedules.
#include "rle_index.hpp"
#include <iostream>
#include <random>
using namespace std;
using namespace rle;
struct Totals {
    ll arrays=0,queries=0,keys=0,born=0,gap=0,steps=0,bridges=0,same=0;
    ll partial=0,ties=0,jumps=0;
    int maxpath=0;
} stats;

Summary brute(const vector<int>& a,int l,int r,Price x) {
    Summary out{};
    array<bool,4> found{};
    array<ll,4> best{};
    vector<ll> pref(a.size()+1);
    for(int i=0;i<int(a.size());++i) pref[i+1]=pref[i]+a[i];
    for(int k=1;k<=r-l;++k) for(int i=l;i+k<=r;++i) {
        ll mass=pref[i+k]-pref[i];
        ll y=mass*x.d-x.p*k;
        for(int h:{P,S,U,T}) {
            if((h==P||h==T)&&i!=l) continue;
            if((h==S||h==T)&&i+k!=r) continue;
            if(found[h]&&y==best[h]) ++stats.ties;
            if(!found[h]||y>best[h]) {
                best[h]=y;out[h]={k,mass,i,i+k};found[h]=true;
            }
        }
    }
    return out;
}

void one(const vector<int>& a,bool exhaustive,mt19937& rng) {
    vector<Run> runs;
    for(int y:a) {
        if(runs.empty()||runs.back().value!=y) runs.push_back({1,y});
        else ++runs.back().length;
    }
    int n=int(a.size());
    ++stats.arrays;
    vector<array<int,4>> cases;
    if(exhaustive) {
        for(int l=0;l<n;++l) for(int r=l+1;r<=n;++r)
            for(int p=-5;p<=5;++p) cases.push_back({l,r,p,2});
    } else for(int k=0;k<52;++k) {
        int l=rng()%n,r=l+1+rng()%(n-l);
        cases.push_back({l,r,int(rng()%95)-47,1+int(rng()%13)});
    }
    auto ks=Index(runs,2,false).keys();
    for(auto g:ks) {
        int l=rng()%n,r=l+1+rng()%(n-l);
        cases.push_back({l,r,int(g.p),int(g.d)});
        cases.push_back({0,n,int(g.p),int(g.d)});
    }
    vector<Summary> want;
    for(auto t:cases) want.push_back(brute(a,t[0],t[1],{t[2],t[3]}));
    for(auto schedule:vector<pair<int,bool>>{{2,false},{3,true},{4,false}}) {
        Index tree(runs,schedule.first,schedule.second);
        for(int i=0;i<int(cases.size());++i) {
            auto [l,r,p,q]=cases[i];
            auto ans=tree.query(l,r,{p,q});
            assert(ans==want[i]);++stats.queries;
        }
        auto& m=tree.audit;
        stats.keys+=m.keys;stats.born+=m.born;stats.gap+=m.holes;
        stats.bridges+=m.bridges;stats.steps+=m.jumps;
        stats.same+=m.same;stats.partial+=m.partial;
        stats.maxpath=max(stats.maxpath,m.max_steps);
    }
}

void hard_permutation() {
    // Every pulse is exposed; selected lists have arbitrary temporal order.
    int n=256;
    vector<int> order(n);
    for(int i=0;i<n;++i) order[i]=i;
    mt19937 rng(7042158);
    shuffle(order.begin(),order.end(),rng);
    ll B=n+1;
    vector<Run> pulses;
    for(int i=0;i<n;++i) {
        if(i) pulses.push_back({B,0});
        ll w=B+order[i]+1;
        pulses.push_back({w,8*B-w});
    }
    vector<int> b(1);
    for(auto u:pulses) b.push_back(b.back()+int(u.length));
    for(auto schedule:vector<pair<int,bool>>{{2,false},{2,true},{3,false},{4,true},{8,false}}) {
        Index tree(pulses,schedule.first,schedule.second);
        for(int rep=0;rep<3000;++rep) {
            int l=rng()%n,r=l+1+rng()%(n-l);
            ll c=B+1+rng()%n;
            int k=l;
            auto at=[&](int i) {
                ll w=pulses[2*i].length;
                return pair<ll,ll>{abs(w-c),w};
            };
            for(int j=l+1;j<r;++j) if(at(j)<at(k)) k=j;
            int hi=b[2*r-1],lo=b[2*l];
            auto ans=tree.query(lo,hi,{8*B-2*c,1});
            assert(ans[U].first==b[2*k]&&ans[U].last==b[2*k+1]);
            ++stats.jumps;
        }
        stats.maxpath=max(stats.maxpath,tree.audit.max_steps);
    }
}

int main() {
    mt19937 rng(340985);
    for(int n=1;n<=7;++n) {
        int count=1;for(int i=0;i<n;++i) count*=3;
        for(int k=0;k<count;++k) {
            vector<int> a(n);
            for(int i=0,c=k;i<n;++i,c/=3) a[i]=2*(c%3)-2;
            one(a,true,rng);
        }
    }
    for(int r=0;r<136;++r) {
        vector<int> a(24+rng()%42);
        for(int i=0;i<int(a.size());++i) switch(r%7) {
            case 0:a[i]=i-30;break;
            case 1:a[i]=30-i;break;
            case 2:a[i]=i%2?7:-18;break;
            case 3:a[i]=min(i,int(a.size())-i);break;
            case 4:a[i]=int(rng()%5)-2;break;
            default:a[i]=int(rng()%59)-29;
        }
        one(a,false,rng);
    }
    hard_permutation();
    cout<<"arrays "<<stats.arrays<<" checks "<<stats.queries<<" equal_events "<<stats.ties
        <<" keys "<<stats.keys<<" born "<<stats.born<<" holes "<<stats.gap<<"\n";
    cout<<"ordinary_jumps "<<stats.steps<<" transfers "<<stats.bridges
        <<" same_run "<<stats.same<<" partial_edges "<<stats.partial
        <<" pulse_ranges "<<stats.jumps<<" max_jump_count "<<stats.maxpath<<"\n";
}
