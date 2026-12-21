// Standalone sparse laminar length -> start catalog, C++17.
// Precondition: distinct lengths, strictly decreasing, laminar intervals,
// 1 <= K <= span <= 10^7. Query by 0-based record ordinal, not predecessor.
// The 64-bit select implementation is an executable finite control.
#ifndef LAMINAR_CATALOG_HPP
#define LAMINAR_CATALOG_HPP
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <vector>

namespace laminar {
using u64=std::uint64_t;
struct Entry {int length,start;};

inline int log_floor(int x) {
    assert(x>0);
    int h=0;
    for(int t=16;t;t/=2) if(x>=(1<<t)) {h+=t;x>>=t;}
    return h;
}

class Bits {
    std::vector<u64> w;
    int count=0;
public:
    void mark(int i) {
        assert(i>=count);
        w.resize(1+i/64);
        w.back()|=u64(1)<<(i%64);
        count=i+1;
    }
    void append(int x,int b) {
        if(!b) return;
        int r=count%64;
        u64 y=u64(x)&((u64(1)<<b)-1);
        if(!r) w.push_back(0);
        w.back()|=y<<r;
        if(r+b>64) w.push_back(y>>(64-r));
        count+=b;
    }
    int get(int i,int b) const {
        if(!b) return 0;
        assert(0<=i&&i+b<=count);
        int r=i%64;
        u64 z=w[i/64]>>r;
        if(r+b>64) z|=w[i/64+1]<<(64-r);
        return int(z&((u64(1)<<b)-1));
    }
    int size() const {return count;}
    u64 block(int i) const {return w[i];}
    std::size_t bytes() const {return w.size()*sizeof(u64);}
};

inline int ones(u64 x) {
    x-=((x>>1)&UINT64_C(0x5555555555555555));
    x=(x&UINT64_C(0x3333333333333333))+((x>>2)&UINT64_C(0x3333333333333333));
    x=(x+(x>>4))&UINT64_C(0x0f0f0f0f0f0f0f0f);
    return int((x*UINT64_C(0x0101010101010101))>>56);
}
inline int lsb(u64 x) {
    int answer=0;
    for(int t=32;t;t/=2)
        if((x&((u64(1)<<t)-1))==0) {x>>=t;answer+=t;}
    return answer;
}

// A finite 64-bit select implementation. Every 64th one is sampled;
// spans over 2048 bits have all positions stored explicitly.
class Select {
    struct Anchor {int pos,spill;};
    Bits bits;
    int total=0;
    std::vector<Anchor> anchors;
    std::vector<int> long_group;
public:
    void mark(int pos) {bits.mark(pos);++total;}
    void seal() {
        int group[64],k=0;
        auto finish=[&]() {
            int id=-1;
            if(group[k-1]-group[0]>=2048) {
                id=int(long_group.size());
                long_group.insert(long_group.end(),group,group+k);
            }
            anchors.push_back({group[0],id});
            k=0;
        };
        for(int i=0;i*64<bits.size();++i) {
            u64 z=bits.block(i);
            while(z) {
                group[k++]=i*64+lsb(z);
                z&=z-1;
                if(k==64) finish();
            }
        }
        if(k) finish();
    }
    int select(int i) const {
        assert(0<=i&&i<total);
        auto [p,slot]=anchors[i/64];
        int k=i%64;
        if(slot>=0) return long_group[slot+k];
        int j=p/64;
        u64 z=bits.block(j)&(~u64(0)<<(p%64));
        for(;;) {
            int m=ones(z);
            if(k<m) {
                while(k--) z&=z-1;
                return j*64+lsb(z);
            }
            k-=m;
            z=bits.block(++j);
        }
    }
    int count() const {return total;}
    int size() const {return bits.size();}
    std::size_t bytes() const {
        return bits.bytes()+anchors.size()*sizeof(Anchor)+long_group.size()*sizeof(int);
    }
};

class Index {
    struct Band {
        int begin=0,cols=0,fields=0,low=0;
        int c_first=0,c_bits=0,h_bits=0;
    };
    int n,depth,capacity,K,length_bits;
    bool tiny;
    Bits lengths,data;
    Select length_high,counts,starts;
    std::vector<Band> directory;
public:
    Index(int span,const std::vector<Entry>& a):
        n(span),depth(span==1?0:1+log_floor(span-1)),capacity(1<<depth),
        K(int(a.size())),length_bits(log_floor(capacity/K)),
        tiny(std::int64_t(K)*K<=capacity) {
        assert(n>0&&n<=10000000&&K>0&&K<=n);
        for(int i=0;i<K;++i) {
            int k=a[i].length;
            assert(k>0&&k<=n&&a[i].start>=0&&a[i].start+k<=n);
            assert(!i||a[i-1].length>k);
            int x=capacity-k;
            lengths.append(x,length_bits);
            length_high.mark(i+(x>>length_bits));
            if(tiny) data.append(a[i].start,depth);
        }
        length_high.seal();
        if(tiny) return;
        directory.resize(depth+1);
        int cpos=0;
        for(int i=0;i<K;) {
            int j=depth-log_floor(a[i].length);
            int G=1<<j,h=capacity>>j;
            int last=i;
            while(last<K&&a[last].length>=h) ++last;
            int m=last-i,low=log_floor(capacity/m);
            int cols=(m+G-1)/G;
            Band& b=directory[j];
            b={i,cols,data.size(),low,counts.count(),cpos,starts.size()};
            std::vector<int> cells(G*cols),ordinal(m),in_order(m);
            for(int u=0;u<m;++u) {
                int g=a[i+u].start/h;
                ordinal[u]=cells[g*cols+u/G]++;
            }
            int base=0;
            for(int& v:cells) {
                int old=v;
                v=base;base+=old;
                if(m>G) {counts.mark(cpos);cpos+=old+1;}
            }
            assert(base==m);
            for(int u=0;u<m;++u) {
                int start=a[i+u].start,g=start/h;
                int beta=cells[g*cols+u/G]+ordinal[u];
                data.append(g,j);
                data.append(m>G?ordinal[u]:beta,j);
                data.append(start,low);
                in_order[beta]=start;
            }
            for(int u=0;u<m;++u) {
                assert(!u||in_order[u-1]<=in_order[u]);
                starts.mark(b.h_bits+u+(in_order[u]>>low));
            }
            i=last;
        }
        counts.seal();starts.seal();
    }
    int size() const {return K;}
    bool direct() const {return tiny;}
    Entry at(int i) const {
        int rem=lengths.get(i*length_bits,length_bits);
        int k=capacity-(((length_high.select(i)-i)<<length_bits)+rem);
        if(tiny) return {k,data.get(i*depth,depth)};
        int j=depth-log_floor(k),G=1<<j;
        const Band& b=directory[j];
        int u=i-b.begin,pos=b.fields+u*(2*j+b.low);
        int g=data.get(pos,j),beta=data.get(pos+j,j);
        if(b.cols>1) {
            int cell=g*b.cols+u/G;
            beta+=counts.select(b.c_first+cell)-b.c_bits-cell;
        }
        int high=starts.select(b.begin+beta)-b.h_bits-beta;
        return {k,(high<<b.low)+data.get(pos+2*j,b.low)};
    }
    int payload_bits() const {
        return lengths.size()+length_high.size()+data.size()+counts.size()+starts.size();
    }
    std::size_t live_bytes() const {
        return lengths.bytes()+length_high.bytes()+data.bytes()+counts.bytes()
              +starts.bytes()+directory.size()*sizeof(Band);
    }
};
} // namespace laminar
#endif
