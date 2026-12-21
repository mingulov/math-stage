// Static exact range maximum-sum segments at rational offsets. GNU C++17.
// SPDX-License-Identifier: Apache-2.0
#pragma once

#include "packed_bits.hpp"

#include <limits>
#include <utility>

namespace omss {

struct Price {
    std::int64_t num;
    std::uint32_t den = 1;  // 0 is reserved for minus infinity during construction
};

struct Answer {
    __int128 score;        // numerator in units of 1/price.den; not reduced
    std::uint32_t i, j;    // [i,j)
};

struct QueryStats {
    std::uint32_t root = 0, bridge = 0, visits = 0, fringe = 0;
};

struct Audit {
    std::uint64_t intervals = 0, keys = 0, near = 0, shallow = 0, deep = 0;
    std::uint64_t bridges = 0, tails = 0;
    std::uint32_t masks = 0;
};

namespace detail {

using i32 = std::int32_t;
using i64 = std::int64_t;
using wide = __int128;
using std::vector;

inline u32 width(u32 x) {
    return x ? u32(std::numeric_limits<unsigned>::digits - __builtin_clz(x)) : 0;
}

inline bool less(Price a, Price b) {
    if (!a.den || !b.den) return !a.den && b.den;
    return wide(a.num) * b.den < wide(b.num) * a.den;
}

struct Span {
    u32 i, j;
    u32 len() const { return j - i; }
};

enum Source : u32 { P, S, U, Left, Right };
using Summary = std::array<Span, 3>;
using Catalogs = std::array<vector<Span>, 3>;

// All scoring and catalog arithmetic is exact, including at ties.
struct Array {
    static constexpr u32 limit = 1U << 20;
    u32 n, cap, block;
    vector<i64> f;

    Array(const vector<i32>& a, u32 requested) {
        if (a.empty() || a.size() > limit) throw std::invalid_argument("array length");
        n = u32(a.size());
        u32 h = width(n - 1);
        cap = 1U << h;
        u32 cutoff = 1U << width(std::max(1U, h) - 1);
        block = requested ? requested : cutoff;
        if (block > cutoff || (block & (block - 1))) throw std::invalid_argument("block");
        f.resize(cap + 1);
        for (u32 j = 0; j < cap; ++j) f[j + 1] = f[j] + (j < n ? a[j] : 0);
    }

    i64 sum(Span a) const { return f[a.j] - f[a.i]; }

    Price cross(Span longer, Span shorter) const {
        return {sum(longer) - sum(shorter), longer.len() - shorter.len()};
    }

    wide score(Span a, Price x) const {
        return wide(sum(a)) * x.den - wide(a.len()) * x.num;
    }

    Span best(Span a, Span b, Price x) const {
        wide diff = score(a, x) - score(b, x);
        if (diff) return diff > 0 ? a : b;
        if (a.len() != b.len()) return a.len() < b.len() ? a : b;
        return a.i < b.i ? a : b;
    }

    Summary join(Summary a, Summary b, Price x) const {
        return {best(a[P], {a[P].i, b[P].j}, x),
                best(b[S], {a[S].i, b[S].j}, x),
                best(best(a[U], b[U], x), {a[S].i, b[P].j}, x)};
    }

    Summary fringe(u32 l, u32 r, Price x) const {
        Span one{l, l + 1};
        Summary s{one, one, one};
        for (u32 j = l + 1; j < r; ++j) {
            Span next{j, j + 1};
            s[P] = best(s[P], {l, j + 1}, x);
            s[S] = best(next, {s[S].i, j + 1}, x);
            s[U] = best(s[U], s[S], x);
        }
        return s;
    }

    // Identical unrestricted and boundary catalogs need only one stream.
    static u32 alias(const Catalogs& cat) {
        for (u32 s : {P, S})
            if (cat[U].size() == cat[s].size() &&
                std::equal(cat[U].begin(), cat[U].end(), cat[s].begin(),
                           [](Span a, Span b) { return a.i == b.i && a.j == b.j; }))
                return s;
        return U;
    }

    // Two directed hull scans and a Cartesian stack; no sorting by price.
    Catalogs catalogs(u32 l, u32 m) const {
        Catalogs out;
        auto push = [&](u32 kind, Span z) {
            auto& hull = out[kind];
            while (hull.size() > 1 &&
                   !less(cross(hull[hull.size()-2], hull.back()), cross(hull.back(), z)))
                hull.pop_back();
            hull.push_back(z);
        };
        u32 r = l + m;
        vector<Span> bucket(m+1);
        auto emit = [&](u32 i, u32 j) {
            Span z{i, j};
            Span& prior = bucket[j-i];
            if (!prior.j || sum(prior) < sum(z) || (sum(prior) == sum(z) && i < prior.i))
                prior = z;
        };
        for (u32 k = m; k; --k) {
            push(P, {l, l+k});
            push(S, {r-k, r});
            emit(r-k, r-k+1);
        }
        auto slope = [&](u32 i, u32 j) -> Price { return {f[j]-f[i], j-i}; };
        vector<u32> incoming(m), hull{r};
        for (u32 j = l+1; j < r; ++j) {
            u32 i = j-1;
            while (i > l && !less(slope(incoming[i-l], i), slope(i, j)))
                i = incoming[i-l];
            incoming[j-l] = i;
        }
        struct Cut { Price weight; u32 pos; };
        vector<Cut> cuts;
        auto pop = [&](u32 i) {
            cuts.pop_back();
            emit(i, cuts.empty() ? r : cuts.back().pos);
        };
        for (u32 j = r-1; j > l; --j) {
            while (hull.size() > 1 &&
                   !less(slope(hull.back(), hull[hull.size()-2]), slope(j, hull.back())))
                hull.pop_back();
            Price d = std::min(slope(incoming[j-l], j), slope(j, hull.back()), less);
            hull.push_back(j);
            while (!cuts.empty() && !less(cuts.back().weight, d)) pop(j);
            cuts.push_back({d, j});
        }
        while (!cuts.empty()) pop(l);
        for (u32 k = m; k; --k) if (bucket[k].j) push(U, bucket[k]);
        return out;
    }
};

// A delimiter stores one unit per path edge. A path unit has one bit;
// an origin unit has four. Both layouts use the same decoder.
struct Fields {
    Select bounds;
    u32 data = 0;

    static Fields create(Pool& p, const Positions& delimiters, u32 stride) {
        u32 total = delimiters.back() + 1 - u32(delimiters.size());
        return {Select(p, delimiters.back() + 1, delimiters),
                p.allocate((total * stride + 63) / 64)};
    }

    std::pair<u32, u32> locate(const Pool& p, u32 i) const {
        u32 a = bounds.at(p, i) - i;
        return {a, bounds.at(p, i+1) - (i+1) - a};
    }
};

struct Directory { Select count, high; };

// Three bit planes encode seven tags. 000,001,010 denote local P,S,U.
// 1ab denotes a child source: b selects left/right, a marks distant
// referrals. Six rank channels suffice, including rank of all distant tags.
struct Routes {
    static constexpr u32 hops = 2, distant = 5;
    u32 data = 0, prefix = 0;

    static u32 source(u32 tag) { return tag < 4 ? tag : Left + (tag & 1); }

    static u64 lane(const u64* w, u32 s) {
        u64 a = w[0], b = w[1], c = w[2];
        switch (s) {
            case P: return ~(a | b | c);
            case S: return a & ~(b | c);
            case U: return b & ~(a | c);
            case Left: return c & ~a;
            case Right: return c & a;
            default: return b & c;
        }
    }

    Routes() = default;
    Routes(Pool& p, const vector<std::uint8_t>& codes) {
        u32 n = u32(codes.size()), counts[6] = {};
        data = p.allocate(3*((n+63)/64));
        prefix = p.allocate(3*(n/256));
        for (u32 j = 0; j < n; ++j) {
            u32 t = codes[j];
            u32 base = data + 3*(j/64);
            for (u32 b = 0; b < 3; ++b)
                p.words[base+b] |= u64((t >> b) & 1U) << (j%64);
            ++counts[source(t)];
            if (t >= 6) ++counts[distant];
            if (j%256 == 255)
                for (u32 s = 0; s < 6; ++s) p.put(prefix, ((j/256)*6+s)*32, 32, counts[s]);
        }
    }

    u32 tag(const Pool& p, u32 j) const {
        const u64* w = p.words.data() + data + 3*(j/64);
        u32 r = j%64;
        return u32(((w[0] >> r) & 1) | (((w[1] >> r) & 1) << 1) |
                   (((w[2] >> r) & 1) << 2));
    }

    u32 rank(const Pool& p, u32 s, u32 j) const {
        u32 b = j/256;
        u32 count = b ? u32(p.get(prefix, ((b-1)*6+s)*32, 32)) : 0;
        const u64* w = p.words.data() + data;
        for (u32 i = b*4; i < j/64; ++i)
            count += u32(__builtin_popcountll(lane(w + 3*i, s)));
        if (j%64) count += u32(__builtin_popcountll(lane(w + 3*(j/64), s) & mask(j%64)));
        return count;
    }
};

struct Node {
    std::array<Select, 3> lengths;
    Fields paths;
    Rank crossing;
    Select starts;
    u32 micro = 0, large = 0, unrestricted = U;

    Routes source;
    Fields origins;
    u32 size = 0, choice = 0, directory = 0;
};

// Temporary only. Local slots are assigned as each merged list is emitted.
struct Item { Price key; u32 owner, slot; };
using Items = vector<Item>;

struct Impl : Array {
    Pool pool;
    vector<Node> nodes;
    vector<Directory> dirs;

    Impl(const vector<i32>& a, u32 requested, Audit* audit)
        : Array(a, requested), nodes(2 * (cap / block)) {
        build(1, 0, cap, audit);
        pool.words.shrink_to_fit();
        dirs.shrink_to_fit();
    }

    u32 span(u32 v) const { return cap >> (width(v) - 1); }
    static u32 depth(u32 v, u32 w) { return width(w) - width(v); }

    void encode_local(u32 v, u32 l, u32 m, const Catalogs& cat) {
        Node& a = nodes[v];
        a.unrestricted = alias(cat);
        for (u32 kind : {P, S, U}) {
            if (kind == U && a.unrestricted != U) break;
            Positions marks;
            for (Span z : cat[kind]) marks.push_back(m - z.len());
            a.lengths[kind] = Select(pool, m, marks);
        }
        if (a.unrestricted != U) return;
        Positions micro, boundaries{0}, paths, crossing, starts;
        for (Span z : cat[U]) {
            if (z.len() <= block) {
                // Its crossing node might be below the retained tree.
                micro.push_back(z.i);
                continue;
            }
            u32 u = cap + z.i, t = cap + z.j - 1;
            u32 w = u >> width(u ^ t), d = depth(v, w);
            paths.push_back(w - (v << d));
            boundaries.push_back(boundaries.back() + d + 1);
            if (v == w) {
                crossing.push_back(m - z.len());
                starts.push_back(z.i - l + u32(starts.size()));
            }
        }
        a.micro = pool.ints(micro.data(), u32(micro.size()));
        a.large = u32(paths.size());
        if (!paths.empty()) {
            a.paths = Fields::create(pool, boundaries, 1);
            for (u32 i = 0; i < paths.size(); ++i)
                pool.put(a.paths.data, boundaries[i]-i, boundaries[i+1]-boundaries[i]-1,
                         paths[i]);
        }
        if (!starts.empty()) {
            a.crossing = Rank(pool, m, crossing);
            a.starts = Select(pool, starts.back() + 1, starts);
        }
    }

    Span interval(u32 v, u32 kind, u32 i) const {
        const Node& a = nodes[v];
        u32 m = span(v), l = v * m - cap;
        if (kind == U) kind = a.unrestricted;
        u32 k = m - a.lengths[kind].at(pool, i);
        if (kind == P) return {l, l+k};
        if (kind == S) return {l+m-k, l+m};
        u32 start;
        if (i >= a.large) {
            start = u32(pool.get(a.micro, (i - a.large) * 32, 32));
        } else {
            auto [pos, d] = a.paths.locate(pool, i);
            u32 w = (v << d) + u32(pool.get(a.paths.data, pos, d));
            u32 size = m >> d;
            const Node& home = nodes[w];
            start = w * size - cap;
            if (home.unrestricted == S) start += size - k;
            if (home.unrestricted == U) {
                u32 j = home.crossing.rank(pool, size - k);
                start += home.starts.at(pool, j) - j;
            }
        }
        return {start, start + k};
    }

    // Merge up to five monotone streams, maintaining the local slot of each key
    // and a tag for each source. Ties follow source order.
    Items merge(u32 v, const Catalogs& cat, const Items& left, const Items& right) {
        Node& a = nodes[v];
        const Items* children[] = {&left, &right};
        u32 sizes[] = {u32(cat[P].size()), u32(cat[S].size()), u32(cat[U].size()),
                       u32(left.size()), u32(right.size())};
        if (a.unrestricted != U) sizes[U] = 0;
        Price keys[5] = {{0, 0}, {0, 0}, {0, 0}, {0, 0}, {0, 0}};
        for (u32 s : {Left, Right}) if (sizes[s]) keys[s] = children[s-Left]->front().key;
        for (u32 k : sizes) a.size += k;
        u32 emitted[5] = {};
        vector<std::uint8_t> tags(a.size);
        Items items;
        items.reserve(a.size);
        for (u32 p = 0; p < a.size; ++p) {
            u32 s = 5;
            for (u32 t = 0; t < 5; ++t)
                if (emitted[t] < sizes[t] && (s == 5 || less(keys[t], keys[s]))) s = t;
            u32 i = emitted[s]++;
            if (s <= U) {
                items.push_back({keys[s], v, p});
                tags[p] = std::uint8_t(s);
                if (i+1 < sizes[s]) keys[s] = cross(cat[s][i], cat[s][i+1]);
            } else {
                const Items& child = *children[s-Left];
                items.push_back(child[i]);
                bool far = depth(v, child[i].owner) > Routes::hops;
                tags[p] = std::uint8_t(4 + (s-Left) + 2*far);
                if (i+1 < sizes[s]) keys[s] = child[i+1].key;
            }
        }
        a.source = Routes(pool, tags);
        return items;
    }

    // Only distant referrals use the directory. All positions, blocks
    // and ranks below refer to their filtered subsequence, not A_v.
    void encode_origins(u32 v, u32 m, const Items& items) {
        Node& a = nodes[v];
        u32 shallow = (width(m)-1) / 2;
        Positions bounds{0}, far;
        bool need_dir = false;
        for (u32 p = 0; p < a.size; ++p) {
            u32 d = depth(v, items[p].owner);
            if (d <= Routes::hops) continue;
            if (d <= shallow) need_dir = true;
            far.push_back(p);
            bounds.push_back(bounds.back() + 1 + d);
        }
        if (far.empty()) return;
        struct Scratch { Positions count, high; };
        vector<Scratch> tmp;
        if (need_dir) {
            tmp.resize(2U << shallow);
            for (u32 d = Routes::hops+1; d <= shallow; ++d) {
                u32 blocks = ((u32(far.size()) - 1) >> (2*d)) + 1;
                for (u32 j = 1U << d; j < (2U << d); ++j) tmp[j].count.resize(blocks);
            }
        }
        a.origins = Fields::create(pool, bounds, 4);
        for (u32 p = 0; p < far.size(); ++p) {
            const Item& item = items[far[p]];
            u32 w = item.owner, d = depth(v, w);
            u32 j = item.slot, path = w - (v << d), pos = 4*(bounds[p]-p);
            u64 low = j;
            if (d <= shallow) {
                auto& dir = tmp[(1U << d) + path];
                u32 before = dir.count[p >> (2*d)]++;
                dir.high.push_back((j >> d) + u32(dir.high.size()));
                low = (u64(before) << d) | (j & mask(d));
            }
            pool.put(a.origins.data, pos, 3*d, low);
            pool.put(a.origins.data, pos + 3*d, d, path);
        }
        a.directory = u32(dirs.size());
        for (u32 j = 2U << Routes::hops; j < tmp.size(); ++j) {
            auto& count = tmp[j].count;
            auto& high = tmp[j].high;
            u32 sum = 0;
            for (u32& c : count) { u32 next = sum + c + 1; c = sum; sum = next; }
            dirs.push_back({Select(pool, sum, count),
                            Select(pool, high.empty() ? 0 : high.back()+1, high)});
        }
    }

    // With s promoted keys <= x the only possible child counts are
    // 2s-1, 2s, 2s+1. Mark the reachable ones by three bits of a nibble.
    // Bit 3 picks the representative of pair s (when that pair exists).
    u32 bridge_code(u32 v, u32 s) const {
        return u32(pool.get(nodes[v].choice, 4*s, 4));
    }

    u32 chosen(u32 u, u32 t) const {
        return 2*t + (bridge_code(u, t) >> 3);
    }

    Items promote(u32 v, const Items& items) {
        Node& a = nodes[v];
        Items up;
        u32 pairs = a.size/2;
        up.reserve(pairs);
        a.choice = pool.allocate((pairs+16)/16);
        for (u32 s = 0; s < pairs; ++s) {
            u32 second = u32(width(items[2*s+1].owner) < width(items[2*s].owner));
            pool.put(a.choice, 4*s + 3, 1, second);
            up.push_back(items[2*s + second]);
        }
        // Zero cannot be an answer: every catalog starts with -infinity.
        for (u32 t = 1; t <= a.size; ++t) {
            if (t < a.size && !less(items[t-1].key, items[t].key)) continue;
            u32 s = t/2;
            if ((t & 1) && s < pairs && chosen(v, s) < t) ++s;
            pool.put(a.choice, 4*s + (t+1-2*s), 1, 1);
        }
        return up;
    }

    std::pair<u32, u32> owner(u32 v, u32 p) const {
        const Node& a = nodes[v];
        u32 tag = a.source.tag(pool, p);
        if (tag < 6) {
            for (u32 t = 0; t < Routes::hops && tag >= 4; ++t) {
                u32 k = nodes[v].source.rank(pool, Routes::source(tag), p);
                v = 2*v + (tag & 1);
                p = chosen(v, k);
                tag = nodes[v].source.tag(pool, p);
            }
            assert(tag < 3);
            return {v, p};
        }
        p = a.source.rank(pool, Routes::distant, p);
        auto [off, d] = a.origins.locate(pool, p);
        u32 pos = off * 4;
        u32 path = u32(pool.get(a.origins.data, pos + 3*d, d));
        u32 w = (v << d) + path;
        u64 low = pool.get(a.origins.data, pos, 3*d);
        if (2*d > width(cap) - width(v)) return {w, u32(low)};
        const auto& dir = dirs[a.directory + (1U << d) + path - (2U << Routes::hops)];
        u32 group = p >> (2*d);
        u32 i = dir.count.at(pool, group) - group + u32(low >> d);
        u32 j = ((dir.high.at(pool, i) - i) << d) + u32(low & mask(d));
        return {w, j};
    }

    Price key(u32 v, u32 p) const {
        auto [w, j] = owner(v, p);
        const auto& s = nodes[w].source;
        u32 kind = s.tag(pool, j);
        u32 i = s.rank(pool, kind, j);
        if (!i) return {0, 0};
        return cross(interval(w, kind, i-1), interval(w, kind, i));
    }

    u32 advance(u32 v, u32 s, Price x, QueryStats* stats) const {
        u32 possible = bridge_code(v, s) & 7U, middle = 2*s;
        assert(possible);
        auto included = [&](u32 p) {
            if (stats) ++stats->bridge;
            return !less(x, key(v, p));
        };
        // A known count needs no probe. Otherwise test the largest
        // remaining count first. A tied pair may skip the middle count.
        if ((possible & 4) && (possible == 4 || included(middle))) return middle + 1;
        if ((possible & 2) && (!(possible & 1) || included(middle-1))) return middle;
        return middle - 1;
    }

    // Optional, construction-only checks against the uncompressed lists.
    void check(u32 v, u32 m, const Catalogs& cat, const Items& items, Audit& log) const {
        auto require = [](bool ok) {
            if (!ok) throw std::logic_error("range index construction audit");
        };
        const auto& a = nodes[v];
        for (u32 s : {P, S, U}) {
            for (u32 i = 0; i < cat[s].size(); ++i) {
                Span z = interval(v, s, i);
                require(z.i == cat[s][i].i && z.j == cat[s][i].j);
                ++log.intervals;
            }
        }
        Positions hist(width(m));
        u32 sampled = 0, counts[6] = {};
        for (u32 p = 0; p < a.size; ++p) {
            auto [w, j] = owner(v, p);
            require(w == items[p].owner && j == items[p].slot);
            require(j < nodes[w].size);
            Price x = key(v, p);
            require(x.den == items[p].key.den && x.num == items[p].key.num);
            ++log.keys;
            u32 d = depth(v, w);
            ++hist[d];
            if (d) {
                if (d <= Routes::hops) ++log.near;
                else if (2*d < width(m)) ++log.shallow;
                else ++log.deep;
            }
            u32 tag = a.source.tag(pool, p);
            require((tag >= 6) == (d > Routes::hops));
            require(a.source.rank(pool, Routes::distant, p) == counts[Routes::distant]);
            counts[Routes::distant] += u32(tag >= 6);
            u32 set = 0;
            for (u32 s = 0; s < 5; ++s) {
                require(a.source.rank(pool, s, p) == counts[s]);
                if (Routes::source(tag) == s) {
                    require(d ? s == Left + ((w >> (d-1)) & 1U) : s <= U);
                    ++counts[s];
                    ++set;
                }
            }
            require(set == 1);
            if (p) require(!less(x, items[p-1].key));
            if (v == 1) continue;
            // Each distinct child price is the right endpoint of a group of
            // equal keys. Verify the bridge after that entire tied group.
            if (p / 2 < a.size / 2) {
                u32 first = p & ~1U;
                bool second = width(items[first+1].owner) < width(items[first].owner);
                require(chosen(v, p / 2) == first + second);
                sampled += u32(first + second == p);
            }
            if (p+1 == a.size || less(x, items[p+1].key)) {
                log.masks |= 1U << (bridge_code(v, sampled) & 7U);
                require(advance(v, sampled, x, nullptr) == p+1);
                ++log.bridges;
            }
        }
        for (u32 s = 0; s < 6; ++s) require(a.source.rank(pool, s, a.size) == counts[s]);
        u32 tail = 0;
        for (u32 d = u32(hist.size()); d; --d) {
            tail += hist[d-1];
            require(tail <= (6*m >> (d-1)));
            ++log.tails;
        }
    }

    // Depth-first builds retain only the promoted lists of completed siblings.
    Items build(u32 v, u32 l, u32 m, Audit* audit) {
        Items left, right;
        if (m > block) {
            left = build(2*v, l, m/2, audit);
            right = build(2*v+1, l+m/2, m/2, audit);
        }
        auto cat = catalogs(l, m);
        encode_local(v, l, m, cat);
        auto items = merge(v, cat, left, right);
        Items{}.swap(left);
        Items{}.swap(right);
        encode_origins(v, m, items);
        Items up = v > 1 ? promote(v, items) : Items{};
        if (audit) check(v, m, cat, items, *audit);
        return up;
    }

    Summary visit(u32 v, u32 start, u32 m, u32 z, u32 l, u32 r,
                  Price x, QueryStats* stats) const {
        if (stats) ++stats->visits;
        const auto& source = nodes[v].source;
        if (l == start && r == start+m) {
            Summary out;
            for (u32 s : {P, S}) out[s] = interval(v, s, source.rank(pool, s, z)-1);
            u32 kind = nodes[v].unrestricted;
            out[U] = kind == U ? interval(v, U, source.rank(pool, U, z)-1) : out[kind];
            return out;
        }
        if (m == block) {
            if (stats) stats->fringe += r-l;
            return fringe(l, r, x);
        }
        u32 mid = start + m/2;
        auto child = [&](u32 b, u32 i, u32 j) {
            u32 u = 2*v + b;
            u32 pos = advance(u, source.rank(pool, Left + b, z), x, stats);
            return visit(u, b ? mid : start, m/2, pos, i, j, x, stats);
        };
        if (r <= mid) return child(0, l, r);
        if (l >= mid) return child(1, l, r);
        auto a = child(0, l, mid);
        auto b = child(1, mid, r);
        return join(a, b, x);
    }
};

}  // namespace detail

class Index : private detail::Impl {
    using u32 = std::uint32_t;

public:
    static constexpr u32 max_size = limit;

    // block_size=0 chooses the next power of two >= max(1,ceil(log2 n)).
    // A smaller power of two down to 1 is allowed. No input reference is kept.
    explicit Index(const std::vector<std::int32_t>& a, u32 block_size = 0,
                   Audit* audit = nullptr) : Impl(a, block_size, audit) {}

    u32 block() const { return Impl::block; }
    u32 height() const { return detail::width(cap) - 1; }

    struct Bytes { std::size_t object, prefix, nodes, directories, pool; };
    Bytes bytes() const {
        return {sizeof(*this), f.capacity() * sizeof(f[0]), nodes.capacity() * sizeof(nodes[0]),
                dirs.capacity() * sizeof(dirs[0]), pool.words.capacity() * sizeof(pool.words[0])};
    }

    Answer query(u32 l, u32 r, Price x, QueryStats* stats = nullptr) const {
        if (!(l < r && r <= n && x.den)) throw std::invalid_argument("range or price");
        if (stats) *stats = {};
        u32 lo = 0, hi = nodes[1].size;
        while (lo < hi) {
            if (stats) ++stats->root;
            u32 mid = (lo + hi) / 2;
            if (detail::less(x, key(1, mid))) hi = mid;
            else lo = mid + 1;
        }
        auto z = visit(1, 0, cap, lo, l, r, x, stats)[detail::U];
        return {score(z, x), z.i, z.j};
    }
};

}  // namespace omss
