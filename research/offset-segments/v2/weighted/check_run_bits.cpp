// Independent expanded-window checker. Run-length and alternating inputs.
#include "run_bits.hpp"
#include <iostream>
#include <random>
using namespace std;
using namespace rle;
struct Counts {
    ll words=0,trees=0,queries=0,period=0,constant=0,forced=0,whole=0,
       high=0,low=0,edges=0,gap=0,virtual_length=0;
} stats;

vector<Run> run_of(const vector<int>& a){
    vector<Run> r;
    for(int x:a)if(!r.empty()&&r.back().value==x)++r.back().length;
    else r.push_back({1,x});
    return r;
}
Summary brute(const vector<ll>& P0,int l,int r,Price x){
    Summary out{};array<bool,4> found{};array<ll,4> best{};
    for(int k=1;k<=r-l;++k)for(int j=l;j+k<=r;++j){
        ll y=P0[j+k]-P0[j],score=y*x.d-x.p*k;
        for(int f:{P,S,U,T}){
            if(((f==P||f==T)&&j!=l)||((f==S||f==T)&&j+k!=r))continue;
            if(!found[f]||score>best[f]){
                found[f]=true;best[f]=score;out[f]={k,y,j,j+k};
            }
        }
    }
    return out;
}
void one(const vector<int>& a,int w,mt19937& gen,int b1=0){
    ++stats.words;
    auto r=run_of(a);int n=int(a.size());
    vector<ll> p{0};
    for(int x:a)p.push_back(p.back()+x);
    vector<array<int,4>> queries;
    if(n<=10){
        for(int l=0;l<n;++l)for(int h=l+1;h<=n;++h)
            for(int t=-1;t<=2*w+1;++t)queries.push_back({l,h,t,2});
        // Endpoints alone disclose all binary letters at one price when z is known.
        if(w==1&&n>=2){
            int changes=0,second=-1,last=-1;
            for(int i=1;i<n;++i){
                auto q=brute(p,i-1,i+1,{1,2})[U];
                int x=q.last==i+1;
                assert(x==a[i]);
                if(i==1)second=x;else changes+=x!=last;
                last=x;
            }
            int first=second^(int(r.size())-1-changes);
            assert(first==a[0]);
        }
    }else{
        for(int t=0;t<45;++t){
            int l=gen()%n,h=l+1+gen()%(n-l);
            queries.push_back({l,h,int(gen()%(2*w+9))-4,1+int(gen()%9)});
        }
        for(int i=-1;i<=5;++i)queries.push_back({0,n,i,2});
    }
    vector<Summary> expect;
    for(auto [l,h,a,b]:queries)expect.push_back(brute(p,l,h,{a,b}));
    for(int s:{0,b1}){
        RunBits tree(r,w,s);
        ++stats.trees;stats.forced+=s!=0;
        int target=w==1?min(int(r.size()),n-int(r.size())+1):int(r.size());
        assert(tree.blocks()==target);
        if(tree.alternating())++stats.period;else ++stats.constant;
        for(int i=0;i<int(queries.size());++i){
            auto [l,h,x,d]=queries[i];
            auto got=tree.query(l,h,{x,d});
            assert(got==expect[i]);
            ++stats.queries;stats.whole+=l==0&&h==n;
        }
        stats.high+=tree.audit.high;stats.low+=tree.audit.low;
        stats.edges+=tree.audit.transfers;stats.gap+=tree.audit.compressed;
        if(!b1)break;
    }
}
int main(){
    mt19937 gen(993817);
    for(int n=1;n<=9;++n)for(int m=0;m<(1<<n);++m){
        vector<int> a(n);
        for(int j=0;j<n;++j)a[j]=m>>j&1;
        one(a,1,gen,1<<(m%3));
    }
    int count=1;
    for(int n=1;n<=6;++n){
        count*=3;
        for(int m=0;m<count;++m){
            vector<int> a(n);
            for(int j=0,k=m;j<n;++j,k/=3)a[j]=k%3;
            one(a,2,gen,1<<(m%3));
        }
    }
    for(int rep=0;rep<165;++rep){
        int w=rep%5<3?1:rep%5==3?7:100000;
        int n=28+gen()%67;
        vector<int> a(n);
        for(int i=0;i<n;++i){
            a[i]=gen()%(w+1);
            if(i&&rep%5==0)a[i]=a[i-1]^(gen()%12!=0);
            if(i&&rep%5==1)a[i]=a[i-1]^(gen()%9==0);
        }
        one(a,w,gen,1<<(rep%4));
    }
    {
        vector<Run> a{{299999,0},{200000,1},{99999,0},{100000,1}};
        RunBits index(a,1);
        auto u=index.query(0,699998,{1,2})[U];
        assert(u.first==299999&&u.last==699998);
        stats.virtual_length+=699998;
    }
    auto s=stats;
    assert(s.high&&s.low&&s.edges&&s.gap&&s.period&&s.constant);
    cout<<"words="<<s.words<<" trees="<<s.trees<<" windows="<<s.queries
        <<" whole="<<s.whole<<" forced="<<s.forced<<" alternating="<<s.period
        <<" ordinary="<<s.constant<<" high="<<s.high<<" low="<<s.low
        <<" transfers="<<s.edges<<" aggregated="<<s.gap<<" long="<<s.virtual_length<<"\n";
}
