// Independent implementation of the KOI 2025 editorial, subtasks 6 and 7.
// No submission source used. GNU C++17. SPDX-License-Identifier: Apache-2.0
#include <algorithm>
#include <cstdint>
#include <charconv>
#include <cstdio>
#include <limits>
#include <vector>

using i64 = std::int64_t;
using std::vector;
using wide = __int128;
constexpr i64 absent = std::numeric_limits<i64>::lowest();

struct Point {
    int x;
    i64 y;
};

struct Solver {
    vector<i64> p, top;
    vector<Point> a, b;
    explicit Solver(int n) : p(n+1), top(n+1, absent) {
        a.reserve(n/2+1);
        b.reserve(n/2+1);
    }

    static void push(vector<Point>& h, Point z) {
        while (h.size() > 1) {
            Point t = h.back(), s = h[h.size()-2];
            if (wide(t.y-s.y)*(z.x-t.x) > wide(z.y-t.y)*(t.x-s.x)) break;
            h.pop_back();
        }
        h.push_back(z);
    }

    // Prefix indices are [l,r] inclusive; a crossing pair satisfies i<=m<j.
    void visit(int l, int r) {
        if (l >= r) return;
        if (r == l+1) {
            top[1] = std::max(top[1], p[r]-p[l]);
            return;
        }
        int m = (l+r)/2;
        visit(l, m);
        visit(m+1, r);
        a.clear();
        b.clear();
        for (int i = m; i >= l; --i) push(a, {m-i, -p[i]});
        for (int j = m+1; j <= r; ++j) push(b, {j-m, p[j]});

        // Minkowski upper chain: merge the descending edge slopes.
        size_t i = 0, j = 0;
        for (;;) {
            int k = a[i].x + b[j].x;
            top[k] = std::max(top[k], a[i].y + b[j].y);
            if (i+1 == a.size() && j+1 == b.size()) break;
            if (i+1 == a.size()) { ++j; continue; }
            if (j+1 == b.size()) { ++i; continue; }
            wide left  = wide(a[i+1].y-a[i].y) * (b[j+1].x-b[j].x);
            wide right = wide(b[j+1].y-b[j].y) * (a[i+1].x-a[i].x);
            if (left >= right) ++i;
            if (right >= left) ++j;
        }
    }
};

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
    Solver s(n);
    for (int i = 1; i <= n; ++i) {
        i64 x = io.read();
        s.p[i] = s.p[i-1]+x;
    }
    s.visit(0, n);
    // Same query strategy and integer tie convention as the linear solver.
    vector<i64> from{absent};
    vector<int> lengths{1};
    const auto& y = s.top;
    for (int k = 2; k <= n; ++k) {
        if (y[k] == absent) continue;
        i64 first;
        for (;;) {
            int h = lengths.back(), d = k-h;
            i64 delta = y[h]-y[k];
            first = delta >= 0 ? delta/d+1 : -((-delta-1)/d);
            if (first > from.back()) break;
            from.pop_back();
            lengths.pop_back();
        }
        from.push_back(first);
        lengths.push_back(k);
    }
    // A coarse directory reduces random probes on very long envelopes.
    // The total number of entries is linear; binary search is still exact.
    unsigned shift = 0;
    while ((2000000000U >> shift) > from.size()/8) ++shift;
    vector<int> limits((2000000000U >> shift) + 2);
    size_t off = 0;
    for (size_t t = 0; t < limits.size(); ++t) {
        i64 lo = (i64(t) << shift) - 1000000000;
        while (off < from.size() && from[off] < lo) ++off;
        limits[t] = int(off);
    }
    while (q--) {
        i64 x = io.read();
        unsigned b = unsigned(x + 1000000000) >> shift;
        auto at = std::upper_bound(from.begin()+limits[b], from.begin()+limits[b+1], x);
        int k = lengths[at - from.begin() - 1];
        io.emit(y[k] + x*k);
    }
    io.flush();
}
