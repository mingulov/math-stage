// Independent exact controls for the laminar catalog.
#include "laminar.hpp"
#include <algorithm>
#include <cassert>
#include <iostream>
#include <random>
#include <utility>
#include <vector>

using namespace std;
using laminar::Entry;
struct Stats {
    long long arrays=0,sets=0,direct=0,records=0,guards=0;
} stats;

vector<Entry> exact(const vector<int>& a) {
    // All nonempty lengths; first start on equal raw score, then last
    // vertex of largest slope so collinear interior lengths are inactive.
    int n=int(a.size());
    vector<int> sums(n+1,-10000000),start(n+1);
    for(int i=0;i<n;++i) {
        int y=0;
        for(int j=i;j<n;++j) {
            y+=a[j];
            int k=j-i+1;
            if(y>sums[k]) {sums[k]=y;start[k]=i;}
        }
    }
    vector<Entry> out={{1,start[1]}};
    for(int i=1;i<n;) {
        int k=i+1;
        for(int j=k+1;j<=n;++j)
            if((sums[j]-sums[i])*(k-i)>=(sums[k]-sums[i])*(j-i)) k=j;
        i=k;
        out.push_back({i,start[i]});
    }
    reverse(out.begin(),out.end());
    return out;
}

void check(int n,const vector<Entry>& a,bool report=false) {
    laminar::Index index(n,a);
    assert(index.size()==int(a.size()));
    for(int i=0;i<index.size();++i) {
        auto [k,s]=index.at(i);
        assert(a[i].length==k && a[i].start==s);
    }
    ++stats.sets;
    stats.records+=a.size();
    stats.direct+=index.direct();
    if(report) cout<<"span "<<n<<" K "<<a.size()<<" payload_bits "
                   <<index.payload_bits()<<" data_bytes "<<index.live_bytes()
                   <<" explicit_bytes "<<a.size()*sizeof(Entry)<<"\n";
}
void tiny() {
    int cap[]={0,13,9,7,6};
    for(int w=1;w<=4;++w) for(int n=1;n<=cap[w];++n) {
        vector<int> a(n);
        auto go=[&](auto&& self,int i)->void {
            if(i<n) {
                for(int j=0;j<=w;++j) {a[i]=j-2;self(self,i+1);}
                return;
            }
            auto v=exact(a);
            ++stats.arrays;
            if(n<=7) {
                for(int mask=1;mask<(1<<int(v.size()));++mask) {
                    vector<Entry> trimmed;
                    for(int j=0;j<int(v.size());++j) if(mask&(1<<j)) trimmed.push_back(v[j]);
                    check(n,trimmed);
                }
            } else check(n,v);
        };
        go(go,0);
    }
}
void artificial() {
    mt19937 gen(100743);
    for(int z=0;z<1500;++z) {
        int n=1+int(gen()%2000);
        vector<int> unique(n+1,-1);
        auto split=[&](auto&& self,int l,int r)->void {
            unique[r-l]=l;
            if(l+1<r) {
                int m=l+1+int(gen()%(r-l-1));
                self(self,l,m);
                self(self,m,r);
            }
        };
        split(split,0,n);
        vector<Entry> v;
        for(int j=n;j>0;--j) if(unique[j]>=0) v.push_back({j,unique[j]});
        check(n,v);
        v.clear();
        int start=0;
        for(int i=n;i>=1;--i) {
            if(gen()%11<8) v.push_back({i,start});
            start+=int(gen()&1);
        }
        if(!v.empty()) check(n,v);
    }
    // Force large runs of zeros around directory and word boundaries.
    laminar::Select t;
    vector<int> positions;
    int pos=0;
    for(int i=0;i<15000;++i) {
        pos+=1+int(gen()%15)+(i%513==0?4097:0);
        positions.push_back(pos);
        t.mark(pos);
    }
    t.seal();
    for(int i=0;i<int(positions.size());++i) {
        assert(t.select(i)==positions[i]);
        ++stats.guards;
    }
    for(int n:{1023,1024,1025,8191,16384,1000000}) {
        int start=0;
        vector<Entry> v;
        v.reserve(n);
        for(int k=n;k>=1;--k) {
            v.push_back({k,start});
            start+=int(gen()&1);
        }
        check(n,v,n>=1000000);
        for(int div:{2,8,32,128,1024}) {
            vector<Entry> u;
            for(int i=0;i<n;i+=div) u.push_back(v[i]);
            check(n,u,n>=1000000);
        }
        int p=1;
        while(p<n) p*=2;
        int s=1;
        while(s*s<p) ++s;
        for(int k=max(1,s-1);k<=min(n,s+1);++k)
            check(n,vector<Entry>(v.begin(),v.begin()+k));
    }
}
int main() {
    tiny();
    artificial();
    cout<<"arrays "<<stats.arrays<<" catalogs "<<stats.sets
        <<" small "<<stats.direct<<" decoded "<<stats.records
        <<" select_guards "<<stats.guards<<"\n";
}
