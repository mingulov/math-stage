// KOI 2025: Sequence and Queries 46. Standalone GNU C++17.
// SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <cstdint>
#include <charconv>
#include <cstdio>
#include <limits>
#include <vector>

using i64 = std::int64_t;
using wide = __int128;
using std::vector;
constexpr i64 missing = std::numeric_limits<i64>::lowest();

struct Cut {
    i64 sum;
    int length, index;
    bool operator<(const Cut& other) const {
        return wide(sum) * other.length < wide(other.sum) * length;
    }
};

// Coordinates are prefix indices: [i,j) has raw score p[j]-p[i].
// Compute the best raw score in each candidate-length bucket.
void collect(const vector<i64>& p, vector<i64>& best) {
    const int n = int(p.size()) - 1;
    auto edge = [&](int i, int j) { return Cut{p[j]-p[i], j-i, j}; };
    vector<int> left(n);
    for (int j = 1; j < n; ++j) {
        int i = j-1;
        while (i && !(edge(left[i], i) < edge(i, j))) i = left[i];
        left[j] = i;
    }

    vector<int> hull;
    vector<Cut> pending;
    hull.reserve(n);
    pending.reserve(n);
    hull.push_back(n);
    pending.push_back({-1000000001LL, 1, n});  // strictly below every density
    auto close = [&](int j) {
        pending.pop_back();
        int k = pending.back().index;
        best[k-j] = std::max(best[k-j], p[k]-p[j]);
    };
    for (int j = n-1; j > 0; --j) {
        while (hull.size() > 1) {
            int k = hull.back(), t = hull[hull.size()-2];
            if (edge(k, t) < edge(j, k)) break;
            hull.pop_back();
        }
        Cut d = std::min(edge(left[j], j), edge(j, hull.back()));
        d.index = j;
        hull.push_back(j);

        // A right-to-left min-Cartesian stack. A popped node's boundaries
        // are j and the cut now on top. Equal weights favour the left cut.
        while (!(pending.back() < d)) close(j);
        pending.push_back(d);
    }
    while (pending.size() > 1) close(0);
}

// Input/output are white-space separated signed decimal integers.
struct IO {
    static constexpr int size = 1 << 16;
    char in[size], out[size];
    int pos = 0, end = 0, used = 0;

    int get() {
        if (pos == end) {
            end = int(std::fread(in, 1, size, stdin));
            pos = 0;
            if (!end) return EOF;
        }
        return in[pos++];
    }
    int read() {
        int c, value = 0;
        do c = get(); while (c != EOF && c <= ' ');
        bool negative = c == '-';
        if (negative || c == '+') c = get();
        while (c >= '0' && c <= '9') {
            value = 10*value + (c-'0');
            c = get();
        }
        return negative ? -value : value;
    }
    void flush() {
        std::fwrite(out, 1, used, stdout);
        used = 0;
    }
    void emit(i64 x) {
        if (used+24 > size) flush();
        auto endptr = std::to_chars(out+used, out+size, x).ptr;
        *endptr++ = '\n';
        used = int(endptr-out);
    }
} io;

int main() {
    int n = io.read(), q = io.read();
    vector<i64> p(n+1), best(n+1, missing);
    for (int j = 1; j <= n; ++j) {
        i64 a = io.read();
        p[j] = p[j-1] + a;
        best[1] = std::max(best[1], a);
    }
    collect(p, best);

    // In increasing length order. First integer X at which the longer
    // line STRICTLY wins: floor((old_sum - new_sum) / gap) + 1.
    vector<int> length{1};
    vector<i64> start{missing};
    for (int j = 2; j <= n; ++j) {
        if (best[j] == missing) continue;
        for (;;) {
            int i = length.back(), gap = j-i;
            i64 diff = best[i]-best[j];
            i64 x = diff/gap + (diff%gap >= 0);
            if (x > start.back()) {
                start.push_back(x);
                length.push_back(j);
                break;
            }
            start.pop_back();
            length.pop_back();
        }
    }
    // A coarse directory reduces random probes on very long envelopes.
    // The total number of entries is linear; binary search is still exact.
    unsigned shift = 0;
    while ((2000000000U >> shift) > start.size()/8) ++shift;
    vector<int> limits((2000000000U >> shift) + 2);
    size_t off = 0;
    for (size_t t = 0; t < limits.size(); ++t) {
        i64 lo = (i64(t) << shift) - 1000000000;
        while (off < start.size() && start[off] < lo) ++off;
        limits[t] = int(off);
    }
    while (q--) {
        i64 x = io.read();
        unsigned b = unsigned(x + 1000000000) >> shift;
        auto at = std::upper_bound(start.begin()+limits[b], start.begin()+limits[b+1], x);
        int k = length[at - start.begin() - 1];
        io.emit(best[k] + x*k);
    }
    io.flush();
}
