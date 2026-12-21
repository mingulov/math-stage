// KOI Sequence and Queries 46. C++17 in-place endpoint variant.
// -DSTRICT_PORTABLE forces standard integer, byte and bit operations.
#include <cassert>
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <vector>
using std::vector;
using i64=std::int64_t;
using u64=std::uint64_t;
constexpr int bound=1000000000;
struct Slope {
    i64 sum;
    int len;
    bool operator<(const Slope& y) const {
#if defined(__SIZEOF_INT128__) && !defined(STRICT_PORTABLE)
        return __int128(sum)*y.len<__int128(y.sum)*len;
#else
        if(i64(len)*y.len<=9223372036LL) return sum*y.len<y.sum*len;
        const i64 a=sum/len,b=y.sum/y.len;
        return a!=b?a<b:(sum%len)*y.len<(y.sum%y.len)*len;
#endif
    }
};

// All pushes use an index smaller than every live one. The top is the
// least set bit of the last live word. Memory: 12 bytes per 64 indices.
class Marks {
    vector<u64> bits;
    vector<int> ids;
    int size=0;
    static int low(u64 x) {
#if defined(__GNUC__) && !defined(STRICT_PORTABLE)
        return __builtin_ctzll(x);
#else
        int k=0;
        for(int w=32;w;w/=2)
            if(!(x&((u64(1)<<w)-1))) {k+=w;x>>=w;}
        return k;
#endif
    }
public:
    explicit Marks(int n):bits(n/64+1),ids(n/64+1) {}
    int top() const {
        int b=ids[size-1];
        return b*64+low(bits[b]);
    }
    int below() const {
        int b=ids[size-1];
        u64 x=bits[b] & (bits[b]-1);
        if(!x) {b=ids[size-2];x=bits[b];}
        return b*64+low(x);
    }
    bool has(int i) const {
        return (bits[i/64]>>(i%64))&1;
    }
    void reset() {
        std::fill(bits.begin(),bits.end(),0);
        size=0;
    }
    void push(int i) {
        int b=i/64;
        if(!bits[b]) ids[size++]=b;
        bits[b]|=u64(1)<<(i%64);
    }
    void pop() {
        auto& w=bits[ids[size-1]];
        w&=w-1;
        if(!w) --size;
    }
};

class Index {
    int n;
    vector<i64> p;
    vector<int> slot,dir;
    static constexpr int empty=-1;
    unsigned shift=0;
    Slope edge(int i,int j) const {return {p[j]-p[i],j-i};}
    Slope critical(int i) const {
        int k=int(slot[i]);
        return k<i?edge(k,i):edge(i,k);
    }
    i64 value(int len) const {
        int i=slot[len];
        return p[i+len]-p[i];
    }
    void collect(Marks& open,int singleton) {
        for(int j=1;j<n;++j) {
            int i=j-1;
            while(i && !(edge(slot[i],i)<edge(i,j))) i=int(slot[i]);
            slot[j]=int(i);
        }
        // Exactly n-1 pushes (one bits) and n-1 pops (zero bits).
        // Final pops need not be visited explicitly in this pass.
        vector<u64> log((2*n+63)/64);
        int h=n,t=0;
        const Slope guard{-bound-1,1};
        Slope top=guard;
        open.push(n);
        for(int j=n-1;j>0;--j) {
            while(h<n && !(edge(h,slot[h])<edge(j,h))) h=int(slot[h]);
            Slope key=edge(slot[j],j);
            Slope right=edge(j,h);
            if(right<key) {
                key=right;
                slot[j]=int(h);
                h=j;
            }
            while(!(top<key)) {
                open.pop();++t;
                int i=open.top();
                top=i==n?guard:critical(i);
            }
            open.push(j);
            log[t/64]|=u64(1)<<(t%64);
            ++t;
            top=key;
        }

        // Critical links are now dead; replace them by best candidate starts.
        std::fill(slot.begin(),slot.end(),empty);
        slot[1]=int(singleton);
        open.reset();open.push(n);
        int left=n-1;
        for(int k=0;k<2*(n-1);++k) {
            if((log[k/64]>>(k%64))&1) open.push(left--);
            else {
                open.pop();
                int right=open.top(),len=right-left;
                if(slot[len]==empty || p[right]-p[left]>value(len))
                    slot[len]=int(left);
            }
        }
        open.pop();
    }
    static int breakpoint(i64 diff,int gap) {
        i64 first=diff/gap+(diff%gap>=0);
        return int(std::clamp<i64>(first,-bound,bound+1));
    }
    int previous_start(const Marks& open) const {
        int j=n-open.top();
        if(j==1) return -bound-1;
        int i=n-open.below();
        return breakpoint(value(i)-value(j),j-i);
    }
    void finish(Marks& open) {
        int top=-bound-1;
        open.push(n-1);
        for(int j=2;j<=n;++j) if(slot[j]!=empty) {
            i64 raw=value(j);
            for(;;) {
                int i=n-open.top();
                int first=breakpoint(value(i)-raw,j-i);
                if(first>top) {
                    open.push(n-j);top=first;break;
                }
                open.pop();
                top=previous_start(open);
            }
        }
        // A final line first winning beyond the legal domain is not live.
        if(top>bound) open.pop();

        // For each selected length reserve an endpoint not used by any
        // longer live interval. A negative marker chooses the right one.
        vector<u64> seen(n/64+1);
        auto used=[&](int i){return (seen[i/64]>>(i%64))&1u;};
        auto note=[&](int i){seen[i/64]|=u64(1)<<(i%64);};
        for(int j=n;j>0;--j) {
            if(!open.has(n-j)) {slot[j]=0;continue;}
            int a=slot[j],b=a+j;
            assert(!used(a) || !used(b));
            slot[j]=used(a)?-a-1:a+1;
            note(a);note(b);
        }
        slot[0]=0;
        std::fill(seen.begin(),seen.end(),0);
        // Consume small lengths first. Their chosen cells are then dead
        // as prefix sums, but can hold an intercept until permutation.
        for(int j=1;j<=n;++j) if(slot[j]) {
            int t=slot[j],a=t>0?t-1:-t-1,b=a+j,k=t>0?a:b;
            assert(!used(k));
            p[k]=p[b]-p[a];
            slot[j]=k+1;
            note(k);
        }

        // Each live destination has one distinct source. Move paths from
        // unneeded destinations first. What remains is disjoint cycles.
        auto transfer=[&](int start) {
            int i=start;
            i64 saved=p[start];
            while(slot[i]) {
                int next=slot[i]-1;
                slot[i]=0;
                p[i]=next==start?saved:p[next];
                i=next;
            }
        };
        for(int j=1;j<=n;++j) if(slot[j] && !used(j)) transfer(j);
        for(int j=1;j<=n;++j) if(slot[j]) transfer(j);

        int prev=1;
        slot[1]=-bound-1;
        for(int j=2;j<=n;++j) if(open.has(n-j)) {
            int x=breakpoint(p[prev]-p[j],j-prev);
            std::fill(slot.begin()+prev+1,slot.begin()+j+1,x);
            prev=j;
        }
        std::fill(slot.begin()+prev+1,slot.end(),bound+1);
    }
    void sorted(bool ascending) {
        if(ascending) {
            i64 sum=p[n];
            std::reverse(p.begin(),p.end());
            for(auto& x:p) x=sum-x;
        }
        slot[1]=-bound-1;
        for(int i=2;i<=n;++i) slot[i]=1-int(p[i]-p[i-1]);
    }
    void directory() {
        if(n==1) return;
        // Exact direct ranks if the occupied interval is narrow.
        unsigned width=unsigned(slot[n]-slot[2]);
        while((width>>shift)>unsigned(n/4)) ++shift;
        dir.resize((width>>shift)+2);
        int i=2;
        for(int b=0;b<int(dir.size());++b) {
            i64 x=i64(slot[2])+(i64(b)<<shift);
            while(i<=n && slot[i]<x) ++i;
            dir[b]=i-1;
        }
    }
    int length(int x) const {
        if(n==1 || x<slot[2]) return 1;
        if(x>=slot[n]) return n;
        unsigned b=unsigned(x-slot[2])>>shift;
        int hi=dir[b+1];
        if(!shift) return hi;
        int lo=dir[b];
        while(hi>lo) {
            int m=(lo+hi+1)/2;
            if(slot[m]<=x) lo=m;
            else hi=m-1;
        }
        return lo;
    }
public:
    template<class Read>
    Index(int count,Read read):n(count),p(n+1),slot(n+1) {
        i64 sum=0;
        bool rises=false,falls=false;
        int maximum=-bound-1,last=0,singleton=0;
        for(int i=0;i<n;++i) {
            int x=read(i);
            sum+=x;
            p[i+1]=sum;
            rises|=i && x>last;
            falls|=i && x<last;
            if(x>maximum) {maximum=x;singleton=i;}
            last=x;
        }
        if(!rises || !falls) sorted(rises);
        else {
            Marks open(n);
            collect(open,singleton);
            finish(open);
        }
        directory();
    }
    explicit Index(const vector<int>& a):Index(int(a.size()),[&](int i){return a[i];}) {}
    i64 query(int x) const {
        int len=length(x);
        return p[len]+i64(len)*x;
    }
    static constexpr int block=128;
    void batch(const int* x,i64* y,int count) const {
        int l[block],r[block];
        if(n==1) {
            for(int i=0;i<count;++i) y[i]=p[1]+x[i];
            return;
        }
        const int mn=slot[2],mx=slot[n];
        if(!shift) {
            for(int i=0;i<count;++i) {
                unsigned k=unsigned(x[i]-mn);
                if(k<unsigned(mx-mn)) l[i]=dir[k+1];
                else l[i]=x[i]<mn?1:n;
            }
        } else {
            for(int i=0;i<count;++i) {
                unsigned k=unsigned(x[i]-mn);
                if(k<unsigned(mx-mn)) {
                    unsigned b=k>>shift;
                    l[i]=dir[b]; r[i]=dir[b+1];
                } else l[i]=r[i]=x[i]<mn?1:n;
            }
            for(int i=0;i<count;++i) {
                int lo=l[i],hi=r[i];
                while(hi>lo) {
                    int m=(lo+hi+1)/2;
                    if(slot[m]<=x[i]) lo=m;
                    else hi=m-1;
                }
                l[i]=lo;
            }
        }
        for(int i=0;i<count;++i) y[i]=p[l[i]]+i64(l[i])*x[i];
    }
};

#ifndef UNIT_TEST
namespace io {
    constexpr int size=1<<16;
    static char in[size],out[size];
    static int pos=0,end=0,used=0;
    inline char get() {
        if(pos==end) {
            end=int(std::fread(in,1,size,stdin));pos=0;
            if(!end) return 0;
        }
        return in[pos++];
    }
    inline int number() {
        char c=get();
        while(c && c<=' ') c=get();
        bool neg=c=='-';
        if(neg || c=='+') c=get();
        int a=0;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && !defined(STRICT_PORTABLE)
        if(pos+7<=end) {
            u64 t;
            std::memcpy(&t,in+pos-1,8);
            if(!(((t-0x3030303030303030ULL)|(t+0x4646464646464646ULL))&0x8080808080808080ULL)) {
                t&=0x0f0f0f0f0f0f0f0fULL;
                t=(t*10+(t>>8))&0x00ff00ff00ff00ffULL;
                t=(t*100+(t>>16))&0x0000ffff0000ffffULL;
                a=int((t&65535)*10000+(t>>32));
                pos+=7;
                c=get();
            }
        }
#endif
        while(c>='0' && c<='9') {a=10*a+c-'0';c=get();}
        return neg?-a:a;
    }
    inline void flush() {std::fwrite(out,1,used,stdout);used=0;}
    struct Table {
        char part[10000][8]{};
        Table() {
            for(int v=0;v<10000;++v) {
                int w=v;
                for(int j=3;j>=0;--j) {
                    part[v][j]=char('0'+w%10);
                    w/=10;
                }
            }
        }
    };
    static Table decimal;
    inline void four(unsigned v) {
        std::memcpy(out+used,decimal.part[v],4); used+=4;
    }
    inline void leading(unsigned v) {
        int k=1+(v>=10)+(v>=100)+(v>=1000);
        std::memcpy(out+used,decimal.part[v]+(4-k),4); used+=k;
    }
    inline void first(unsigned v) {
        if(v<10000) leading(v);
        else {leading(v/10000);four(v%10000);}
    }
    inline void put(i64 x) {
        if(used+24>size) flush();
        if(x<0) {out[used++]='-';x=-x;}
        u64 v=u64(x);
        if(v>=100000000) {
            first(unsigned(v/100000000));
            unsigned lo=unsigned(v%100000000);
            four(lo/10000);four(lo%10000);
        } else first(unsigned(v));
        out[used++]='\n';
    }
}
int main() {
    int n=io::number(),q=io::number();
    Index solution(n,[](int){return io::number();});
    int x[Index::block]; i64 y[Index::block];
    while(q>0) {
        int k=std::min(q,Index::block);
        for(int i=0;i<k;++i) x[i]=io::number();
        solution.batch(x,y,k);
        for(int i=0;i<k;++i) io::put(y[i]);
        q-=k;
    }
    io::flush();
}
#endif
