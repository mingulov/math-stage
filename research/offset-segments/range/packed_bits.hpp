// Packed primitives for the native range index. Internal, trusted indices only.
// SPDX-License-Identifier: Apache-2.0
#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <vector>

#if defined(__BMI2__) && defined(__x86_64__)
#include <immintrin.h>
#endif

namespace omss::detail {

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using Positions = std::vector<u32>;

inline u64 mask(u32 bits) {
    return bits == 64 ? ~u64{} : (u64{1} << bits) - 1;
}

// Aligned streams share one pool. Only word indices survive a reallocation.
// A write sets bits in a zeroed range; no position is written twice.
struct Pool {
    std::vector<u64> words{0, 0};  // reserve 0,1 for select mode tags

    u32 allocate(u32 count) {
        if (words.size() + count > UINT32_MAX) throw std::length_error("word pool");
        u32 base = u32(words.size());
        words.resize(words.size() + count);
        return base;
    }

    void put(u32 base, u32 pos, u32 width, u64 value) {
        assert(width <= 64 && (value & ~mask(width)) == 0);
        if (!width) return;
        u32 word = base + pos / 64, shift = pos % 64;
        words[word] |= value << shift;
        if (shift + width > 64) words[word + 1] |= value >> (64 - shift);
    }

    u64 get(u32 base, u32 pos, u32 width) const {
        if (!width) return 0;
        u32 word = base + pos / 64, shift = pos % 64;
        u64 value = words[word] >> shift;
        // A short final select subgroup may look into the next stream.
        // Its requested one is known to precede every such bit.
        if (shift + width > 64 && word + 1 < words.size())
            value |= words[word + 1] << (64 - shift);
        return value & mask(width);
    }

    u32 bitmap(u32 size, const Positions& ones) {
        u32 base = allocate((size + 63) / 64);
        for (u32 j : ones) {
            assert(j < size);
            words[base + j / 64] |= u64{1} << (j % 64);
        }
        return base;
    }

    u32 ints(const u32* data, u32 count) {
        u32 base = allocate((count + 1) / 2);
        for (u32 i = 0; i < count; ++i) put(base, 32 * i, 32, data[i]);
        return base;
    }
};

// Exclusive rank. A 32-bit prefix per four words, then <= 4 popcounts.
struct Rank {
    u32 data = 0, prefix = 0;

    Rank() = default;
    Rank(Pool& p, u32 size, const Positions& ones) {
        data = p.bitmap(size, ones);
        prefix = p.allocate((size / 256 + 2) / 2);
        u32 total = 0;
        for (u32 b = 0; b < size / 256; ++b) {
            for (u32 t = 0; t < 4; ++t)
                total += u32(__builtin_popcountll(p.words[data + b * 4 + t]));
            p.put(prefix, (b + 1) * 32, 32, total);
        }
    }

    bool test(const Pool& p, u32 pos) const { return p.get(data, pos, 1); }

    u32 rank(const Pool& p, u32 pos) const {
        u32 block = pos / 256;
        u32 total = u32(p.get(prefix, block * 32, 32));
        for (u32 i = block * 4; i < pos / 64; ++i)
            total += u32(__builtin_popcountll(p.words[data + i]));
        if (pos % 64)
            total += u32(__builtin_popcountll(p.words[data + pos / 64] & mask(pos % 64)));
        return total;
    }
};

inline u32 word_select(u64 x, u32 i) {
    assert(i < u32(__builtin_popcountll(x)));
#if defined(__BMI2__) && defined(__x86_64__)
    return u32(__builtin_ctzll(_pdep_u64(u64{1} << i, x)));
#else
    u32 pos = 0;
    for (u32 width : {32U, 16U, 8U, 4U, 2U, 1U}) {
        u32 left = u32(__builtin_popcountll(x & mask(width)));
        if (i >= left) { i -= left; pos += width; x >>= width; }
    }
    return pos;
#endif
}

// Zero-based select. Sparse streams use direct positions. Dense streams
// group 256 ones, splitting short groups into 16-one subgroups. The decoder
// never scans a gap. Each exceptional group/subgroup pays for its positions
// with its own disjoint span.
struct Select {
    static constexpr u32 group = 256, sub = 16, flag = 1U << 15;
    u32 data = 0, table = 0;

    Select() = default;
    Select(Pool& p, u32 size, const Positions& ones) {
        u32 count = u32(ones.size());
        assert(size < (1U << 31));
        if (count <= 2 || count <= size / 32) {
            data = p.ints(ones.data(), count);
            return;
        }
        data = p.bitmap(size, ones);
        if (size <= 64) { table = 1; return; }
        table = p.allocate((count + group - 1) / group);
        for (u32 lo = 0; lo < count; lo += group) {
            u32 hi = std::min(count, lo + group), first = ones[lo];
            u32 header = table + lo / group;
            if (ones[hi - 1] - first >= flag) {
                u32 base = p.ints(ones.data() + lo, hi - lo);
                p.words[header] = (u64(base) << 32) | (1U << 31);
                continue;
            }
            // Offsets and exception pointers are in 16-bit cells.
            std::array<std::uint16_t, group + group / sub> cells;
            u32 used = (hi - lo + sub - 1) / sub;
            for (u32 j = lo; j < hi; j += sub) {
                u32 end = std::min(hi, j + sub);
                u32 code = ones[j] - first;
                if (ones[end - 1] - ones[j] >= 64) {
                    code = flag | used;
                    for (u32 k = j; k < end; ++k)
                        cells[used++] = std::uint16_t(ones[k] - first);
                }
                cells[(j - lo) / sub] = std::uint16_t(code);
            }
            u32 base = p.allocate((used + 3) / 4);
            for (u32 j = 0; j < used; ++j) p.put(base, j * 16, 16, cells[j]);
            p.words[header] = (u64(base) << 32) | first;
        }
    }

    u32 at(const Pool& p, u32 i) const {
        if (table == 0) return u32(p.get(data, i * 32, 32));
        if (table == 1) return word_select(p.words[data], i);
        u64 header = p.words[table + i / group];
        u32 first = u32(header), base = u32(header >> 32);
        if (first >> 31) return u32(p.get(base, (i % group) * 32, 32));
        u32 code = u32(p.get(base, (i % group / sub) * 16, 16));
        if (code & flag)
            return first + u32(p.get(base, ((code ^ flag) + i % sub) * 16, 16));
        u32 start = first + code;
        return start + word_select(p.get(data, start, 64), i % sub);
    }
};

}  // namespace omss::detail
