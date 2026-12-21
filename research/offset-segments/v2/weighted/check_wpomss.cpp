// Weighted positive OMSS: exact independent brute-force and reduction checks.
#include "wpomss.hpp"
#include <cassert>
#include <iostream>
#include <random>
using namespace std;
using namespace weighted;

struct Stats {
    ll words=0,trees=0,keys=0,calls=0,nonpositive=0,leaf_max=0;
    ll probes=0,at=0,avoid=0,ties=0,partitions=0,cuts=0;
} stats;

vector<Line> all(const vector<Run>& a) {
    vector<Line> v(1);
    for(int i=0;i<int(a.size());++i) {
        ll w=0,b=0;
        for(int j=i;j<int(a.size());++j) {
            w+=a[j].length;b+=a[j].length*a[j].value;
            v.push_back({w,b,i,j+1});
        }
    }
    return v;
}

Line brute(const vector<Line>& v,Price x) {
    Line z{};
    ll best=0;
    for(auto g:v) {
        ll s=g.mass*x.d-g.length*x.p;
        if(s==best&&g.length&&z.length) ++stats.ties;
        if(s>best||(s==best&&(g.length<z.length||
               (g.length==z.length&&g.first<z.first)))) {
            best=s;z=g;
        }
    }
    return z;
}

void one(const vector<Run>& a,bool exhaustive,mt19937& rng) {
    ++stats.words;
    auto v=all(a);
    vector<Price> x={{0,1},{5,1},{1,2},{7,3},{17,1}};
    if(exhaustive) {
        for(auto g:v) for(auto h:v) if(g.length>h.length&&g.mass>=h.mass)
            x.push_back({g.mass-h.mass,g.length-h.length});
        sort(x.begin(),x.end(),earlier);
        x.erase(unique(x.begin(),x.end(),[](auto p,auto r) {
            return !earlier(p,r)&&!earlier(r,p);
        }),x.end());
        int c=int(x.size());
        for(int i=1;i<c;++i)
            x.push_back({x[i-1].p+x[i].p,x[i-1].d+x[i].d});
    } else for(int i=0;i<32;++i) x.push_back({int(rng()%601),1+int(rng()%73)});
    vector<Line> want;
    for(auto p:x) want.push_back(brute(v,p));
    stats.keys+=x.size();
    for(int t:{1,2,3,7,128}) {
        Index tree(a,t);
        ++stats.trees;
        stats.partitions+=tree.nodes();
        stats.cuts+=tree.passes();
        for(int i=0;i<int(x.size());++i) {
            auto g=tree.query(x[i]);
            assert(g==want[i]);
            ++stats.calls;
            stats.nonpositive+=g.length==0;
        }
    }
}

void pulses() {
    // All four-key tuples with repetition and both forbidden and allowed centers.
    for(int q=1;q<=7;++q) {
        ll B=(q+1)*2;
        for(int a=1;a<B;++a) for(int b=1;b<B;++b)
        for(int c=1;c<B;++c) for(int d=1;d<B;++d) {
            vector<ll> w={B+a,B+b,B+c,B+d};
            vector<Run> runs;
            for(ll g:w) {
                if(!runs.empty()) runs.push_back({B,0});
                runs.push_back({g,8*B-g});
            }
            Index idx(runs,2);
            bool away=true,correct=true;
            for(int j=1;j<=q;++j) {
                ll center=B+2*j,price=8*B-2*center;
                auto z=idx.query({price,1});
                assert(z.last==z.first+1&&z.first%2==0);
                ll dist=B;
                for(auto g:w) dist=min(dist,abs(g-center));
                assert(z.mass-z.length*price==center*center-dist*dist);
                away&=z.length!=center;
                correct&=find(w.begin(),w.end(),center)==w.end();
                ++stats.probes;stats.at+=dist==0;
            }
            assert(away==correct);
            stats.avoid+=away;
        }
    }
}

int main() {
    mt19937 rng(935184);
    // Signed alphabet of three run values and durations 1,2; all legal encodings.
    for(int n=1;n<=6;++n) {
        int count=1;
        for(int i=0;i<n;++i) count*=6;
        for(int mask=0;mask<count;++mask) {
            int m=mask;
            vector<Run> a;
            for(int i=0;i<n;++i) {
                Run u={1+(m%2),2*((m/2)%3)-1};
                if(i&&u.value==a.back().value) break;
                a.push_back(u);m/=6;
            }
            if(int(a.size())==n) one(a,true,rng);
        }
    }
    for(int test=0;test<350;++test) {
        int n=6+rng()%73;
        vector<Run> a;
        for(int i=0;i<n;++i) {
            Run r={1+ll(rng()%41),ll(rng()%61)-25};
            if(test%5==1) r.value=i-10;
            if(test%5==2) r.value=32-i;
            if(test%5==3) r.length=1;
            if(test%5==4) r.value=i%2?7:-7;
            if(!a.empty()&&r.value==a.back().value) ++r.value;
            a.push_back(r);
        }
        one(a,false,rng);
    }
    pulses();
    cout<<"words "<<stats.words<<" trees "<<stats.trees<<" prices "<<stats.keys
        <<" oracle_calls "<<stats.calls<<" nonpositive "<<stats.nonpositive
        <<" ties "<<stats.ties<<"\n";
    cout<<"nodes "<<stats.partitions<<" prune_rounds "<<stats.cuts
        <<" pulse_queries "<<stats.probes<<" forbidden_hits "<<stats.at
        <<" avoiding_tuples "<<stats.avoid<<"\n";
}
