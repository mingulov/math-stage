# Native range index: exact witnesses in packed words

[Header](index.hpp) · [Packed primitives](packed_bits.hpp) · [Tests](../tests/native.cpp) · [Raw measurements](../bench/native.json)

This is the arbitrary-range problem, **not** the whole-array [KOI solver](../contest/). The index discards construction catalogs and activation keys. It retains prefix sums, node and directory records, and a shared pool of 64-bit words. Its queries need no allocation or preprocessing of the price.

The implementation is a bounded-integer variant of the [paper](../paper/offset.pdf), not a direct translation of the [Lean proof](../formal/). The main practical trade-off is input dependent: the packed index used less space on several families with long catalogs, while small explicit catalogs were both faster and smaller on random and constant inputs.

## Use

Compile with GNU C++17, with the result directory on the include path:

```cpp
#include "range/index.hpp"
#include <cassert>

int main() {
    omss::Index index({4, -3, 1});
    auto a = index.query(0, 3, {1, 2});  // subtract 1/2 per element
    assert(a.i == 0 && a.j == 1 && a.score == 7);  // score 7/2
}
```

* Input: a nonempty `std::vector<std::int32_t>`, at most 2²⁰ entries. No reference to it is kept.
* A query uses zero-based `uint32_t` boundaries satisfying 0 ≤ l < r ≤ n and a price `{num, den}`, with signed 64-bit numerator and positive unsigned 32-bit denominator. An integer price uses `{num}`.
* Output: a nonempty interval [i,j) and **signed 128-bit numerator**, in the supplied denominator, not reduced. Maximize sum minus price times length, then minimize length, then start. Invalid lengths, block sizes, ranges and zero denominators throw `std::invalid_argument`.
* Optional: `omss::QueryStats q; index.query(l, r, price, &q);` counts root and bridge key probes, visited nodes and entries scanned at the two ends. `index.bytes()` reports object size and retained vector capacities, not allocator overhead or peak memory.

Raw interval sums have magnitude at most 2⁵¹; differences are at most 2⁵². The numerator of a score has magnitude below 2⁸⁴. Score comparisons and all fraction cross products use signed 128-bit arithmetic. No floating point, floor of a real, or machine division of signed prices is needed. The height is at most 20. A 4d-bit origin field is read in two pieces (3d ≤ 60 and d ≤ 20). A per-stream bit offset fits in 32 bits; word-pool allocation checks the 32-bit address limit separately.

## What differs from the paper

Write N for the least power of two ≥ n, H = log₂ N. Build a balanced tree over the zero-padded input. Since no fully covered node contains padding, padding cannot change a local answer.

1. **Trim the tree.** Stop at blocks of B entries, by default the least power of two ≥ max(1,H). The optional second constructor argument selects a smaller power of two, down to 1; zero means default. A partial terminal block is scanned. There are at most two, contributing ≤ 2(B−1) entries. An unrestricted winner of length > B has its crossing node in the retained tree. For shorter winners store starts directly: at most B per node by distinct lengths, fewer than 2N starts in total. The usual nested crossing masks and paths handle longer winners.
2. **Share equal catalogs.** If the unrestricted interval list exactly equals a prefix or suffix list, their activation keys agree too. Keep only the latter stream. When the crossing node is such a node, an ancestor decoding a winner there can recover the start from the length and boundary.
3. **Encode a bridge in four bits.** Promote the shallower origin of each complete pair of child keys, favoring the first on a tie. Let t be the child count through the query price and s the count of its promoted entries through that price. Of the t entries, ⌊t/2⌋ complete pairs contribute one each; only an odd last entry can contribute one more. Thus t belongs to **{2s−1, 2s, 2s+1}**. For each s, three bits record the attainable counts. Set them in one pass over the ends of equal-key runs, including the initial minus-infinity run. The fourth bit records which member of pair s is promoted, when that pair exists. To decode, test the largest remaining count t by comparing the key at t−1 with the price. One possibility needs no probe; three need at most two. In particular a pair tied across a boundary can skip the middle count entirely.
4. **Avoid directories for nearby origins.** Three bit planes distinguish the three local streams and four child tags (side × near/distant). A nearby key takes at most two hops, each using a source rank and the pair-choice bit. For distant keys a sixth rank channel counts preceding distant tags, giving an index in that filtered subsequence. Apply the paper’s origin directory to the subsequence only, using blocks of 4ᵈ **filtered** positions. The slots at each origin remain increasing. Filtering does not increase the tail counts or block-marker budget. Path and origin delimiters count edges; the latter positions are multiplied by four to address the payload.
5. **Use physical word primitives.** Exclusive rank has one counter per channel per 256 positions and at most four popcounts. Sparse selects store positions directly. Denser vectors group 256 ones; groups spanning more than 32,768 positions use explicit positions. Shorter groups use 16-one subgroups. A subgroup spanning more than 64 positions uses 16-bit offsets, otherwise the decoder reads a single unaligned 64-bit window. It uses BMI2 when enabled or six fixed subdivisions otherwise. The selected one always precedes any unrelated bits in that final window. No loop scans a gap.

The first four changes preserve the paper’s asymptotic bounds with its word-model primitives. The depth-first build keeps only the promoted lists of finished siblings along its recursion path, with geometrically decreasing size bounds. A query does one binary search, visits at most 4H+1 nodes, uses at most H+3 root probes and two more per visited edge, and scans at most 2(B−1) fringe entries. The fixed constants in item 5 apply to this finite machine implementation. Timing and allocation measurements do **not** prove asymptotic bounds. The paper’s 137(H+1)N bit count and Lean’s logical bounds are not claims about these C++ allocations.

For controlled comparisons with the same-builder explicit catalogs,
an independently implemented Jo–Köppl v1 layout (two local builders)
and a scan, see [range crossover measurements](../bench/CROSSOVER.md).
These are separate from the original packed-versus-explicit trial archive.

The separate [guarded hybrid](HYBRID.md) is opt-in. It does not change this API or the original benchmark.

## Reproduce

From `research/offset-segments/`:

```sh
make native-check                     # small oracle + archived-log checks + smoke run
make native-full                      # exhaustive and sampled exact checks
make sanitize                         # ASan+UBSan, small native and whole-array tests
build/native-san --full               # larger native sanitizer run
python3 bench/native.py --replay       # rebuild both indexes; verify all output digests
python3 bench/native.py --record build/repeat.json --cpu 3  # choose an available CPU
```

The [test driver](../tests/native.cpp) enumerates all ternary arrays of lengths 1 through 7 and all their subranges. It forms every literal interval line, then checks every unequal-slope intersection, each intervening open cell and both exterior cells. Each price is tested with the default and untrimmed trees. A separate 16-entry example forces the deep-slot case. Larger generated checks use independent linear scans, including extrema of the declared integer types, rational near ties, non-power-of-two lengths and different cutoffs.

The full run checked 162 bitvectors, 3,870 input arrays, 92,288 ranges and **1,981,560 queries**. With the optional construction audit, 9,825,092 local intervals, 12,371,361 augmented keys and 5,344,410 bridge boundaries were compared with transient lists. The keys included 5,544,021 nearby, 245,311 distant directory and 29,758 distant direct-slot referrals. All seven nonempty three-bit bridge masks occurred. Query counters stayed within the bounds above. Portable and native-optimized builds and an ASan+UBSan build agreed. LeakSanitizer was unavailable on the measurement host and disabled there; no leak check is claimed.

## Measurements

[Driver](../bench/native.cpp) · [Runner](../bench/native.py) · [All 24 cases and trial values](../bench/native.json)

The **explicit** baseline shares the local builder, exact arithmetic, block cutoff, identical-catalog suppression and summary operation. It stores one 32-bit length per prefix/suffix record and two 32-bit endpoints per unrestricted record. It too omits activation keys, but binary-searches the local lists independently at each covered node. This is a comparison of representations and query schedules, not an independent correctness oracle.

At n = 1,048,576, each cell below is **packed / explicit**. Times are medians of five fresh-process trials; query time is batch time divided by the query count, not a latency percentile.

| Input | Retained MiB | Build peak MiB | Build ms | Query µs |
|---|---:|---:|---:|---:|
| Increasing | 45.95 / 73.75 | 167.8 / 153.6 | 706 / 331 | 5.164 / 4.756 |
| Notched | 88.76 / 190.75 | 276.4 / 396.2 | 1216 / 546 | 11.272 / 9.400 |
| Tent | 46.74 / 76.09 | 190.5 / 166.5 | 752 / 362 | 5.566 / 5.315 |
| Sawtooth | 41.74 / 53.71 | 90.8 / 104.8 | 596 / 340 | 7.060 / 9.598 |
| Constant | 22.41 / 10.25 | 44.6 / 27.5 | 276 / 248 | 1.613 / 0.709 |
| Random | 32.54 / 17.14 | 59.0 / 39.3 | 905 / 815 | 10.945 / 2.282 |

The largest reduction in retained space here was **53.5% on the notched array**, at the cost of slower construction and queries. Only the sawtooth had both lower retained space and faster queries at this size. For small explicit catalogs the packed overhead dominates. Lower retained space need not mean lower peak RSS: the increasing and tent examples show the reverse.

* Families, zero-based i: i; i minus 3 at indices congruent to 31 modulo 32; min(i,n−1−i); i modulo 4096; zero; signed 32-bit pseudorandom entries. Sizes 16,384, 131,072, 524,289 (just over a capacity boundary) and 1,048,576. The fixed seeds and generation order are in the driver.
* Each case uses 32,768 queries. Draw two indices, sort them and include both endpoints. Draw an array value and add −1/3, 0, +1/3 cyclically. The two programs agreed byte-for-byte on the scaled score and endpoints for all **786,432 generated query instances**, repeated in each trial. The first 16 per case also used independent prefix-minimum scans outside the timing. Repetition is not additional coverage.
* Linux x86-64, GCC 14.2.0 `-std=gnu++17 -O3 -march=native -DNDEBUG`, AMD EPYC 9V45, logical CPU 3, shared cloud host. Program order alternated. Array/query generation, answer buffer allocation, scans and output are untimed; formatting each answer into three binary words is timed. The archive hashes little-endian 16-byte signed score numerators followed by two 4-byte unsigned endpoints per answer.
* Retained bytes include the index object and vector capacities, not allocator overhead. Build peak is the maximum process RSS through construction across the trials, including input and queries. It can include inherited launcher overhead, notably for small cases. No fixed-frequency, cache-state or exclusive-core guarantee.

This follow-up used substantial assistance from OpenAI's GPT-6.3 Astra (`gpt-6.3-astra`) through ChatGPT in design, implementation, testing, measurements and writing. It does not claim a new asymptotic result or formal verification of native code.
