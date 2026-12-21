// End-to-end audit of the epoch decomposition. All four components and exact expanded ties.
#include "epochs_index.hpp"
#include <iostream>
#include <random>
#include <set>
using namespace std;
using namespace rle;
using namespace epoch_parts;

void test_set(mt19937& gen) {
    for(int u:{1,2,3,7,15,16,31,37,120,255,257,600,4095}) {
        RankSet a(u);set<int> b;
        for(int i=0;i<7600;++i) {
            int k=gen()%u;
            if(b.count(k)) {a.erase(k);b.erase(k);} else {a.add(k);b.insert(k);}
            for(int t:{k,int(gen()%u)}) {
                auto p=b.lower_bound(t),q=b.upper_bound(t);
                assert(a.less(t)==(p==b.begin()?-1:*prev(p)));
                assert(a.more(t)==(q==b.end()?-1:*q));
            }
        }
        while(!b.empty()) {a.erase(*b.begin());b.erase(b.begin());}
        assert(a.less(1)==-1&&a.more(-1)==-1);
    }
}

struct Stats {
    ll builds=0,queries=0,events=0,pulses=0,runs=0,keys=0,batches=0;
    ll prefix=0,suffix=0,forks=0,tail=0,macro_steps=0,implicit=0,admitted=0;
    ll crossing=0,shrink=0,partial=0,same=0;
    int maxfork=0,maxdepth=0;
} stats;

void observe(const EpochIndex& a) {
    auto s=a.audit;
    ++stats.builds;stats.events+=s.events;stats.batches+=s.batches;
    stats.prefix+=s.prefix;stats.suffix+=s.suffix;stats.forks+=s.forks;
    stats.tail+=s.tail;stats.macro_steps+=s.steps;stats.implicit+=s.implicit;
    stats.admitted+=s.admitted;stats.crossing+=s.crossing;
    stats.shrink+=s.shrink;stats.partial+=s.partial;stats.same+=s.same;
    stats.maxfork=max(stats.maxfork,s.maxfork);
    stats.maxdepth=max(stats.maxdepth,s.maxdepth);
}

Summary brute(const vector<ll>& v,int l,int r,Price x) {
    Summary out{};
    array<bool,4> found{};
    array<ll,4> best{};
    for(int k=1;k<=r-l;++k) for(int i=l;i+k<=r;++i) {
        ll mass=v[i+k]-v[i],score=mass*x.d-x.p*k;
        for(int h:{P,S,U,T}) {
            if((h==P||h==T)&&i!=l) continue;
            if((h==S||h==T)&&i+k!=r) continue;
            if(!found[h]||score>best[h]) {
                best[h]=score;out[h]={k,mass,i,i+k};found[h]=true;
            }
        }
    }
    return out;
}

void one(const vector<Run>& a,bool exhaustive,mt19937& gen,int group=0) {
    EpochIndex index(a,group);
    vector<ll> pref{0};
    for(auto g:a) for(int j=0;j<g.length;++j) pref.push_back(pref.back()+g.value);
    int n=int(pref.size())-1;stats.runs+=a.size();
    auto test=[&](int l,int r,Price x) {
        Summary expected=brute(pref,l,r,x),got=index.query(l,r,x);
        assert(got==expected);++stats.queries;
    };
    if(exhaustive) {
        for(int l=0;l<n;++l) for(int r=l+1;r<=n;++r) {
            for(int t=-5;t<=5;++t) test(l,r,{t,2});
        }
    } else for(int i=0;i<80;++i) {
        int l=gen()%n,r=l+1+gen()%(n-l);
        test(l,r,{ll(gen()%71)-35,1+ll(gen()%7)});
    }
    auto keys=index.keys();
    for(auto t:keys) {
        ++stats.keys;
        int l=gen()%n,r=l+1+gen()%(n-l);
        test(l,r,t);test(0,n,t);
    }
    observe(index);
}

void huge(mt19937& gen) {
    // All pulses are exposed in a permutation of duration order.
    int n=256;ll B=n+1;
    vector<int> p(n);
    for(int i=0;i<n;++i) p[i]=i;
    shuffle(p.begin(),p.end(),gen);
    vector<Run> a;
    for(int i:p) {
        if(!a.empty()) a.push_back({B,0});
        ll w=B+i+1;a.push_back({w,8*B-w});
    }
    vector<int> b{0};
    for(auto g:a) b.push_back(b.back()+int(g.length));
    for(int g:{1,2,3,4,5,8,9}) {
        EpochIndex tree(a,g);
        for(int rep=0;rep<2100;++rep) {
            int l=gen()%n,r=l+1+gen()%(n-l);
            ll c=B+1+gen()%n;
            int k=l;
            auto at=[&](int i) {
                ll w=a[2*i].length;
                return pair<ll,ll>{abs(w-c),w};
            };
            for(int j=l+1;j<r;++j) if(at(j)<at(k)) k=j;
            int hi=b[2*r-1],lo=b[2*l];
            auto ans=tree.query(lo,hi,{8*B-2*c,1});
            assert(ans[U].first==b[2*k]&&ans[U].last==b[2*k+1]);
            ++stats.pulses;
        }
        observe(tree);
    }
}
int main() {
    mt19937 gen(29273);
    test_set(gen);
    int count=1;
    for(int n=1;n<=7;++n) {
        count*=3;
        for(int k=0;k<count;++k) {
            vector<Run> a;
            for(int i=0,t=k;i<n;++i,t/=3) {
                int y=(t%3-1)*2;
                if(a.empty()||a.back().value!=y) a.push_back({1,y}); else ++a.back().length;
            }
            one(a,true,gen);
        }
    }
    for(int rep=0;rep<140;++rep) {
        int n=10+gen()%28;
        vector<Run> a;
        for(int i=0;i<n;++i) {
            ll x=rep%7==0?i:rep%7==1?-i:rep%7==2?7:rep%7==3?i%2:ll(gen()%19)-9;
            a.push_back({1+ll(gen()%4),x});
        }
        one(a,false,gen,rep%6);
    }
    huge(gen);
    auto s=stats;
    assert(s.prefix&&s.suffix&&s.forks&&s.crossing&&s.tail&&s.maxfork==1&&s.shrink);
    cout<<"builds="<<s.builds<<" queries="<<s.queries<<" pulse_queries="<<s.pulses
        <<" keys="<<s.keys<<" events="<<s.events<<" equal_batches="<<s.batches
        <<" admitted="<<s.admitted<<" shrink="<<s.shrink<<"\n";
    cout<<"prefix="<<s.prefix<<" suffix="<<s.suffix<<" forks="<<s.forks
        <<" maxfork="<<s.maxfork<<" tail="<<s.tail<<" steps="<<s.macro_steps
        <<" maxdepth="<<s.maxdepth<<" implicit="<<s.implicit<<" crossing="<<s.crossing
        <<" partial="<<s.partial<<" same="<<s.same<<"\n";
}
