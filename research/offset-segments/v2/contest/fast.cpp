// KOI Sequence and Queries 46. Throughput-oriented C++17 variant.
// -DSTRICT_PORTABLE forces standard integer and bit operations.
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
    static constexpr i64 missing=std::numeric_limits<i64>::lowest();
    int n;
    vector<i64> p,raw;
    vector<int> slot,dir;
    unsigned shift=0;

    Slope edge(int i,int j) const {return {p[j]-p[i],j-i};}
    Slope critical(int i) const {
        return slot[i]<i?edge(slot[i],i):edge(i,slot[i]);
    }
    void general() {
        for(int j=1;j<n;++j) {
            int i=j-1;
            while(i && !(edge(slot[i],i)<edge(i,j))) i=slot[i];
            slot[j]=i;
        }
        Marks open(n);
        open.push(n);
        auto close=[&](int left) {
            open.pop();
            int right=open.top(),len=right-left;
            raw[len]=std::max(raw[len],p[right]-p[left]);
            return right;
        };
        int h=n;
        const Slope guard{-bound-1,1};
        Slope top=guard;
        for(int j=n-1;j>0;--j) {
            while(h<n && !(edge(h,slot[h])<edge(j,h))) h=slot[h];
            Slope key=edge(slot[j],j);
            Slope right=edge(j,h);
            if(right<key) {
                key=right;
                slot[j]=h;
                h=j;
            }
            // Otherwise j can never improve a right density at any i<j.
            // Its old left link already stores its critical slope.
            while(!(top<key)) {
                int i=close(j);
                top=i==n?guard:critical(i);
            }
            open.push(j);
            top=key;
        }
        while(open.top()!=n) close(0);
        open.pop();

        // Same bit stack, now keyed by n-length.
        slot[1]=-bound-1;
        open.push(n-1);
        for(int j=2;j<=n;++j) if(raw[j]!=missing) {
            i64 sum=raw[j];
            for(;;) {
                int i=n-open.top(),gap=j-i;
                i64 diff=raw[i]-sum;
                i64 first=diff/gap+(diff%gap>=0);
                int x=int(std::clamp<i64>(first,-bound,bound+1));
                if(x>slot[i]) {
                    slot[j]=x;open.push(n-j);break;
                }
                open.pop();
            }
        }
        // Every inactive length inherits the NEXT active breakpoint.
        // upper_bound(...)-1 then lands on an active length without select.
        int next=bound+1,current=n-open.top();
        for(int i=n;i>=1;--i) {
            if(i==current) {
                next=slot[i];open.pop();
                if(i>1) current=n-open.top();
            } else slot[i]=next;
        }
    }
    // The upper level sets of a weakly unimodal sequence are intervals.
    // Peel a smaller endpoint to expose the best remaining interval.
    void unimodal() {
        int l=0,r=n;
        for(int j=n;j>1;--j) {
            raw[j]=p[r]-p[l];
            int a=int(p[l+1]-p[l]),b=int(p[r]-p[r-1]);
            slot[j]=1-std::min(a,b);
            if(a<b) ++l; else --r;
        }
        slot[1]=-bound-1;
    }
    void directory() {
        if(n==1) return;
        // Exact direct ranks if the occupied interval is narrow.
        unsigned width=unsigned(slot[n]-slot[2]);
        while((width>>shift)>unsigned(2*n)) ++shift;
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
    Index(int count,Read read):n(count),p(n+1),raw(n+1,missing),slot(n+1) {
        i64 sum=0;
        bool descending=false,monotone=true;
        int last=-bound;
        for(int i=0;i<n;++i) {
            int x=read(i);
            sum+=x;
            p[i+1]=sum;
            if(x<last) descending=true;
            else if(x>last && descending) monotone=false;
            last=x;
            raw[1]=std::max<i64>(raw[1],x);
        }
        if(monotone) unimodal(); else general();
        vector<i64>().swap(p);
        directory();
    }
    explicit Index(const vector<int>& a):Index(int(a.size()),[&](int i){return a[i];}) {}
    i64 query(int x) const {
        int len=length(x);
        return raw[len]+i64(len)*x;
    }
    static constexpr int block=128;
    void batch(const int* x,i64* y,int count) const {
        int l[block],r[block];
        if(n==1) {
            for(int i=0;i<count;++i) y[i]=raw[1]+x[i];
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
        for(int i=0;i<count;++i) y[i]=raw[l[i]]+i64(l[i])*x[i];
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
