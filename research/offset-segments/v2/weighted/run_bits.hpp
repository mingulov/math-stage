// RLE / alternating-block hybrid, semantic C++17 audit for expanded windows.
// Real compressed block prefix tapes. Full-width top catalogs and debug
// FC ranks are retained in the audit, not the physical bit bound.
#ifndef RUN_BITS_HPP
#define RUN_BITS_HPP
#include "epochs_index.hpp"
namespace rle {
class SparseSum {
    int w=0,lo=0;
    laminar::Bits low;
    laminar::Select hi;
public:
    void make(const vector<ll>& v) {
        while((v.back()>>w)>ll(v.size()))++w;
        lo=std::min(w,25);
        for(int i=0;i<int(v.size());++i) {
            hi.mark(i+int(v[i]>>w));
            low.append(int(v[i]&((ll(1)<<lo)-1)),lo);
            low.append(int((v[i]>>lo)&((ll(1)<<(w-lo))-1)),w-lo);
        }
        hi.seal();
    }
    int length_field() const{return w;}
    ll at(int i) const {
        return (ll(hi.select(i)-i)<<w)+(ll(low.get(i*w+lo,w-lo))<<lo)+low.get(i*w,lo);
    }
};
class RunBits {
    int N=0,m=0,B=1,G=0,scale=1;
    SparseSum lengths,masses;
    laminar::Bits first;
    struct Catalog {Tape list[3];Line all;};
    struct Top {
        Catalog c;
        vector<Hit> aug;
        vector<std::array<int,5>> rank;
        vector<int> samples;
    };
    vector<Top> high;
    vector<std::unique_ptr<EpochIndex>> low;
    int pos(int i)const{return int(lengths.at(i));}
    int locate(int x) const {
        int l=0,r=m;
        while(r-l>1) {int i=(l+r)/2;if(pos(i)<=x)l=i;else r=i;}
        return l;
    }
    int value(int i,int p)const{
        if(alternating())return 2*(first.get(i,1)^((p-pos(i))&1));
        return int((masses.at(i+1)-masses.at(i))/(pos(i+1)-pos(i)));
    }
    // Preserve four individual letters on each side and at most
    // one extra on the left so the averaged middle has even length.
    vector<Run> atoms(int i,int l,int r)const{
        assert(pos(i)<=l&&l<r&&r<=pos(i+1));
        if(!alternating())return {{r-l,value(i,l)}};
        vector<Run> out;
        int mid=std::max(0,(r-l-8)/2)*2;
        int left=mid?r-mid-4:r;
        for(int j=l;j<left;++j)out.push_back({1,value(i,j)});
        if(mid) {
            out.push_back({mid,1});
            for(int j=r-4;j<r;++j)out.push_back({1,value(i,j)});
            audit.compressed+=mid;
        }
        assert(out.size()<=10);
        return out;
    }
    static Catalog single(int p,Run v){
        int q=p+int(v.length);Catalog a;
        a.all={v.length,v.length*v.value,p,q};
        for(int f:{P,S,U}){
            append(a.list[f],a.all);
            int i=f==S?q-1:p;
            if(q>p+1)append(a.list[f],{1,v.value,i,i+1});
        }
        return a;
    }
    static Catalog merge(const Catalog& a,const Catalog& b){
        Catalog t;t.all=join(a.all,b.all);
        for(auto& q:b.list[P])append(t.list[P],join(a.all,q.a));
        for(auto& q:a.list[P])append(t.list[P],q.a);
        for(auto& q:a.list[S])append(t.list[S],join(q.a,b.all));
        for(auto& q:b.list[S])append(t.list[S],q.a);
        Tape crossed;
        auto& A=a.list[S];auto& C=b.list[P];
        int i=0,j=0;
        for(;;){
            append(crossed,join(A[i].a,C[j].a));
            bool x=i+1==int(A.size()),y=j+1==int(C.size());
            if(x&&y)break;
            if(y||(!x&&before(A[i+1].x,C[j+1].x)))++i;
            else if(x||before(C[j+1].x,A[i+1].x))++j;
            else {++i;++j;}
        }
        const Tape* v[3]={&a.list[U],&b.list[U],&crossed};
        int k[3]={};
        for(;;){
            Line best{};
            for(int f:{0,1,2})if(k[f]<int(v[f]->size())){
                Line g=(*v[f])[k[f]].a;
                if(g.length>best.length||
                   (g.length==best.length&&preferred(g,best,{0,1})==g))best=g;
            }
            if(!best.length)break;
            append(t.list[U],best);
            for(int f:{0,1,2})if(k[f]<int(v[f]->size())&&
                    (*v[f])[k[f]].a.length==best.length)++k[f];
        }
        return t;
    }
    void build(int id,int l,int r) {
        auto& h=high[id];
        std::array<vector<Hit>,5> source;
        if(l+1==r){
            vector<Run> v;
            int k=l*B,p=pos(k);
            for(int i=k;i<std::min(k+B,m);++i){
                auto a=atoms(i,pos(i),pos(i+1));
                v.insert(v.end(),a.begin(),a.end());
            }
            low[l]=std::make_unique<EpochIndex>(v);
            vector<Catalog> t;
            for(auto a:v){t.push_back(single(p,a));p+=int(a.length);}
            for(int w=1;w<int(t.size());w*=2)
                for(int i=0;i+w<int(t.size());i+=2*w)t[i]=merge(t[i],t[i+w]);
            h.c=std::move(t[0]);
        }else{
            int a=(l+r)/2;
            build(2*id,l,a);build(2*id+1,a,r);
            h.c=merge(high[2*id].c,high[2*id+1].c);
            for(int f:{0,1}){
                auto& w=high[2*id+f];
                for(int k=1;k<int(w.aug.size());k+=2){
                    auto g=w.aug[k];g.from=f+3;source[f+3].push_back(g);
                    w.samples.push_back(k);
                }
            }
        }
        for(int f:{P,S,U}){
            auto& t=h.c.list[f];
            for(int i=0;i<int(t.size());++i)source[f].push_back({t[i].x,id,f,i,f});
        }
        std::array<int,5> rank{};
        h.rank.push_back(rank);
        for(;;){
            int k=-1;
            for(int j=0;j<5;++j)if(rank[j]<int(source[j].size())&&
                (k<0||before(source[j][rank[j]].price,source[k][rank[k]].price)))k=j;
            if(k<0)break;
            h.aug.push_back(source[k][rank[k]++]);h.rank.push_back(rank);
        }
    }
    Summary top(int id,int l,int r,int L,int R,int k,Price x)const{
        auto& h=high[id];
        if(L<=l&&r<=R){
            Summary s{};
            for(int f:{P,S,U})s[f]=h.c.list[f][h.rank[k][f]-1].a;
            s[T]=h.c.all;return s;
        }
        int j=(l+r)/2;
        auto sub=[&](int side){
            int w=2*id+side;
            auto& c=high[w];
            int t=h.rank[k][3+side];
            int q=t?c.samples[t-1]+1:0;
            if(q<int(c.aug.size())&&!before(x,c.aug[q].price))++q;
            assert((!q||!before(x,c.aug[q-1].price))&&
                  (q==int(c.aug.size())||before(x,c.aug[q].price)));
            ++audit.transfers;
            return top(w,side?j:l,side?r:j,L,R,q,x);
        };
        if(R<=j)return sub(0);
        if(L>=j)return sub(1);
        auto a=sub(0),b=sub(1);
        return combine(a,b,x);
    }
    Summary trim(int i,int l,int r,Price x)const{
        Summary out{};bool first=true;
        for(auto a:atoms(i,l,r)){
            Line all{a.length,a.value*a.length,l,l+int(a.length)};
            int end=all.last;
            Line L{1,a.value,l,l+1},R{1,a.value,end-1,end};
            Summary t{preferred(all,L,x),preferred(all,R,x),preferred(all,L,x),all};
            out=first?t:combine(out,t,x);first=false;l=end;
        }
        return out;
    }
public:
    struct Stats {ll low=0,high=0,transfers=0,compressed=0;};
    mutable Stats audit;
    bool alternating()const{return scale==2;}
    int blocks()const{return m;}
    RunBits(const vector<Run>& a,int W,int forced=0) {
        assert(!a.empty()&&W>0&&W<=1000000);
        for(auto s:a){
            assert(s.length>0&&s.length<=1000000-N&&s.value>=0&&s.value<=W);
            N+=int(s.length);
        }
        int z=int(a.size());
        if(W==1&&z>N-z+1)scale=2;
        vector<ll> L{0},Y{0};
        if(alternating()){
            int p=0;
            auto cut=[&](int x){
                int y=p-int(L.back());
                if(y>0){
                    L.push_back(p);Y.push_back(Y.back()+y/2+(y%2)*x);
                    first.append(x,1);
                }
            };
            int current=int(a[0].value);
            for(auto u:a){
                ++p;
                for(int j=1;j<u.length;++j){
                    cut(current);current=int(u.value);++p;
                }
            }
            cut(current);
        }else{
            for(auto u:a){L.push_back(L.back()+u.length);Y.push_back(Y.back()+u.value*u.length);}
        }
        m=int(L.size())-1;lengths.make(L);masses.make(Y);
        assert(m==(alternating()?N-z+1:z));
        while(B<m&&ll(B)*m*m<ll(W)*N*N)B*=2;
        if(forced)B=forced;
        G=(m+B-1)/B;
        high.resize(4*G);low.resize(G);
        build(1,0,G);
    }
    Summary query(int l,int r,Price x)const{
        assert(0<=l&&l<r&&r<=N&&x.d>0&&x.d<=1000000);
        assert(-1000000000000LL<=x.p&&x.p<=1000000000000LL);x.p*=scale;
        int i=locate(l),j=locate(r-1);
        Summary ans{};bool empty=true;
        auto push=[&](Summary w){ans=empty?w:combine(ans,w,x);empty=false;};
        auto small=[&](int a,int b){
            int k=a/B,p=pos(k*B);
            assert(a<b&&b<=(k+1)*B);
            auto out=low[k]->query(pos(a)-p,pos(b)-p,x);
            for(auto& t:out){t.first+=p;t.last+=p;}
            ++audit.low;push(out);
        };
        if(i==j)push(trim(i,l,r,x));
        else{
            if(l>pos(i)){push(trim(i,l,pos(i+1),x));++i;}
            int end=r==pos(j+1)?j+1:j;
            if(i<end&&i%B){int q=std::min(end,i+B-i%B);small(i,q);i=q;}
            int stop=end==m?m:end/B*B;
            if(i<stop){
                int a=0,b=int(high[1].aug.size());
                while(a<b){
                    int q=(a+b)/2;
                    if(before(x,high[1].aug[q].price))b=q;else a=q+1;
                }
                push(top(1,0,G,i/B,(stop+B-1)/B,a,x));++audit.high;i=stop;
            }
            if(i<end)small(i,end);
            if(end==j)push(trim(j,pos(j),r,x));
        }
        for(auto& t:ans){assert(t.mass%scale==0);t.mass/=scale;}
        return ans;
    }
};
} // namespace rle
#endif
