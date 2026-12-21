// KOI 2025, Sequence and Queries 46 (BOJ 34208, QOJ 16599).
// C++17. -DCOMPACT_PREFIX for smaller storage; -DSTRICT_PORTABLE to force
// the exact ISO C++ comparison and bit scan even on compilers with extensions.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

using std::vector;
using i64=std::int64_t;
using u64=std::uint64_t;
constexpr int bound=1000000000;

#ifdef COMPACT_PREFIX
// One 32-bit low part per prefix; one absolute high part per 512 entries.
// The signed high-part difference is at most ceil(511*10^9/2^32)=119.
struct Prefix {
    static constexpr i64 bias=i64(1)<<50;
    vector<std::uint32_t> lo;
    vector<int> bank;
    vector<std::int8_t> delta;
    explicit Prefix(int n):lo(n+1),bank(n/512+1),delta(n+1) {}
    void put(int i,i64 p) {
        i64 z=bias+p;
        int high=int(z>>32);
        if(i%512==0) bank[i/512]=high;
        lo[i]=std::uint32_t(z);
        delta[i]=std::int8_t(high-bank[i/512]);
    }
    i64 operator[](int i) const {
        return (i64(bank[i/512]+delta[i])<<32)+lo[i]-bias;
    }
};
#else
struct Prefix {
    vector<i64> p;
    explicit Prefix(int n):p(n+1) {}
    void put(int i,i64 s) {p[i]=s;}
    i64 operator[](int i) const {return p[i];}
};
#endif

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
    int n;
    Prefix p;
    // win[len] is a starting index, not a 64-bit candidate sum.
    // slot[i] is first a lower-hull link, then a critical link, then
    // the first integer shift for a line on the answer envelope.
    vector<int> win,slot,directory;
    unsigned shift=0;

    Slope edge(int i,int j) const {return {p[j]-p[i],j-i};}
    Slope critical(int i) const {
        return slot[i]<i?edge(slot[i],i):edge(i,slot[i]);
    }
    i64 value(int len) const {
        int i=win[len];
        return p[i+len]-p[i];
    }
    void candidates() {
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
            if(win[len]<0 || p[right]-p[left]>value(len)) win[len]=left;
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
        for(int j=2;j<=n;++j) if(win[j]>=0) {
            i64 raw=value(j);
            for(;;) {
                int i=n-open.top(),gap=j-i;
                i64 diff=value(i)-raw;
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
public:
    template<class Read>
    Index(int count,Read read):n(count),p(n),win(n+1,-1),slot(n+1) {
        i64 sum=0; int maximum=-bound-1;
        p.put(0,0);
        for(int i=0;i<n;++i) {
            int x=read(i);
            sum+=x;
            p.put(i+1,sum);
            if(x>maximum) {maximum=x;win[1]=i;}
        }
        candidates();
        while((2000000000u>>shift)>unsigned(n/64)) ++shift;
        directory.resize((2000000000u>>shift)+2);
        int i=1;
        for(int k=0;k<int(directory.size());++k) {
            i64 lower=(i64(k)<<shift)-bound;
            while(i<=n && slot[i]<lower) ++i;
            directory[k]=i;
        }
    }
    explicit Index(const vector<int>& a):Index(int(a.size()),[&](int i){return a[i];}) {}
    i64 query(int x) const {
        unsigned b=unsigned(x+bound)>>shift;
        auto at=std::upper_bound(slot.begin()+directory[b],slot.begin()+directory[b+1],x);
        int len=int(at-slot.begin())-1;
        return value(len)+i64(x)*len;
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
        while(c>='0' && c<='9') {a=10*a+c-'0';c=get();}
        return neg?-a:a;
    }
    inline void flush() {std::fwrite(out,1,used,stdout);used=0;}
    inline void put(i64 x) {
        if(used+24>size) flush();
        used=int(std::to_chars(out+used,out+size,x).ptr-out);
        out[used++]='\n';
    }
}
int main() {
    int n=io::number(),q=io::number();
    Index solution(n,[](int){return io::number();});
    while(q--) io::put(solution.query(io::number()));
    io::flush();
}
#endif
