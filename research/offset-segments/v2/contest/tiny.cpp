// KOI 2025 Sequence and Queries 46. Event replay variant.
// Standalone C++17. -DSTRICT_PORTABLE avoids wide integer and CTZ extensions.
#define COMPACT_PREFIX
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
    int below() const {
        int b=ids[size-1];
        u64 x=bits[b] & (bits[b]-1);
        if(!x) {b=ids[size-2];x=bits[b];}
        return b*64+low(x);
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
    Prefix p;
    using Word=std::uint32_t;
    static constexpr Word empty=~Word(0);
    vector<Word> slot;
    vector<int> dir;
    vector<unsigned char> extra;
    unsigned width=5,shift=0;
    Word mask=0;

    Slope edge(int i,int j) const {return {p[j]-p[i],j-i};}
    Slope critical(int i) const {
        int k=int(slot[i]);
        return k<i?edge(k,i):edge(i,k);
    }
    i64 value(int len) const {
        int i=int(slot[len]&mask);
        return p[i+len]-p[i];
    }
    void collect(Marks& open,int singleton) {
        for(int j=1;j<n;++j) {
            int i=j-1;
            while(i && !(edge(slot[i],i)<edge(i,j))) i=int(slot[i]);
            slot[j]=Word(i);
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
                slot[j]=Word(h);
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
        slot[1]=Word(singleton);
        open.reset();open.push(n);
        int left=n-1;
        for(int k=0;k<2*(n-1);++k) {
            if((log[k/64]>>(k%64))&1) open.push(left--);
            else {
                open.pop();
                int right=open.top(),len=right-left;
                if(slot[len]==empty || p[right]-p[left]>value(len))
                    slot[len]=Word(left);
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
        // 36 bits per length: width for the maximizing start, shift
        // low bits of the biased breakpoint. High bits live in dir.
        dir.resize(((2000000001u)>>shift)+2);
        extra.resize(n/2+1);
        int b=int(dir.size())-1,next=bound+1,current=n-open.top();
        for(int i=n;i>=1;--i) {
            Word start=0;
            if(i==current) {
                next=std::max(-bound,previous_start(open));
                start=slot[i];open.pop();
                if(i>1) current=n-open.top();
            }
            Word x=Word(next+bound);
            while(b>int(x>>shift)) dir[b--]=i+1;
            slot[i]=start | ((x>>4)<<width);
            extra[i/2]|=static_cast<unsigned char>((x&15)<<((i&1)*4));
        }
        while(b>=0) dir[b--]=1;
    }
    Word low(int i) const {
        return ((slot[i]>>width)<<4)|((extra[i/2]>>((i&1)*4))&15);
    }
public:
    template<class Read>
    Index(int count,Read read):n(count),p(n),slot(n+1) {
        while((1u<<width)<unsigned(n)) ++width;
        mask=(1u<<width)-1;
        shift=36-width;
        i64 sum=0; int maximum=-bound-1,singleton=0;
        p.put(0,0);
        for(int i=0;i<n;++i) {
            int x=read(i);
            sum+=x;
            p.put(i+1,sum);
            if(x>maximum) {maximum=x;singleton=i;}
        }
        Marks open(n);
        collect(open,singleton);
        finish(open);
    }
    explicit Index(const vector<int>& a):Index(int(a.size()),[&](int i){return a[i];}) {}
    i64 query(int x) const {
        Word u=Word(x+bound),b=u>>shift,key=u&((1u<<shift)-1);
        int lo=dir[b],hi=dir[b+1];
        while(lo<hi) {
            int mid=(lo+hi)/2;
            if(low(mid)<=key) lo=mid+1;
            else hi=mid;
        }
        int len=lo-1;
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
