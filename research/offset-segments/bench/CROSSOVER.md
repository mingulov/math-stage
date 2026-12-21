# A range-index comparison, not another KOI benchmark

This experiment asks when spending memory and build time on a static index
pays off for queries with **both** arbitrary endpoints and a price. It is
not the [KOI 2025 experiment](README.md), where the input array never changes
and each query supplies only an integer shift. For example, on
`[4,4,−9,3,3]` at price zero, the whole-array winner is `[0,2)`, but the
winner in `[2,5)` is `[3,5)`. At price three that window instead returns
`[3,4)`. A whole-array hull cannot answer the second or third question.

## What is compared

| Variant | Query structure | Local catalog builder | Scope of comparison |
| --- | --- | --- | --- |
| `packed` | Native packed fractional cascade with direct decoding | Two directional scans and Cartesian length buckets | The index in [range/index.hpp](../range/index.hpp) |
| `tight` | Explicit endpoint/length records, same catalog aliasing; binary search in each covered node | Same as `packed` | Controlled comparison of packing/cascading, not Jo–Köppl |
| `jk_linear` | Two threshold trees and an explicit unrestricted keyed catalog per canonical node | Same linear builder | Jo–Köppl v1 **query structure**, with construction replaced |
| `jk_sakai` | Same query structure and keyed catalog as `jk_linear` | Independent split forests and deletion enumeration | Jo–Köppl v1 structure with a Sakai-style builder, adapted as below |
| `scan` | Direct prefix-minimum scan of the requested interval | None | Raw array only, Θ(range length) time |

The baseline code is [independent](range_baselines.hpp), derived from
[Jo and Köppl arXiv v1 §§3.1–3.2](https://arxiv.org/abs/2607.18739v1)
and [Sakai CPM 2024 §§3.1–3.2](https://doi.org/10.4230/LIPIcs.CPM.2024.26).
All variants return the scaled score, shortest length, and earliest start.
The upper bounds are not measured instruction counts:

* v1 **Theorem 7**: O(n log³ n) construction, O(n log n) stored words,
  O(log² n) query for real α ≥ 0. Published [SWAT Theorem 8](https://doi.org/10.4230/LIPIcs.SWAT.2026.23)
  states α > 0 and the same bounds. Its general-range query uses an
  endpoint dynamic program rather than the v1 summary formulation
  benchmarked here. The positive-integer specialization of the published
  paper and v1 Theorem 13's trade-off are not measured.
* Using the linear block solver in `jk_linear` reduces construction to
  O(n log n); this does **not** make its explicit layout or query cascaded.
  It is an important practical control: a measurement against
  `jk_sakai` alone would conflate packing and a faster catalog builder.
* The [Lean result](../formal/RAM.md) proves O(n log n) construction,
  O(n) words **including** live build workspace and O(log n) worst-case
  query for a charged exact-real and word-RAM schedule. Tape construction,
  rank/select and the indicated primitive costs are contracts. The
  proof is not a timing prediction or a certificate for any C++ in this
  experiment. The paper's prior-art bounds are not lower bounds on what
  a tuned explicit implementation can do.

| Source component | Implemented and tested | Difference from literal source |
| --- | --- | --- |
| v1 prefix sum array, arbitrary nonempty [l,r) | One shared-style signed 64-bit prefix array per index; exact signed 128-bit scoring | Rational prices and bounded signed integer data, not a physical real RAM |
| SBST, one threshold per internal node per direction | Hull length separates the two child classes. Suffix goes right at equality; prefix goes left. Follow one path per anchored answer. | Use true switch even when negative (clipping to zero gives identical branches on α ≥ 0). Padding to the next power of two and a common leaf cutoff B; a terminal directional read scans at most B entries. |
| Lemma 1 unrestricted list | Explicit activation prices, two endpoint fields, right-active binary search. Tests cover equal active prices and tied endpoints. | Store exact 64-bit numerators and 32-bit denominators; earliest start extends Jo–Köppl's tie convention. Store just the unrestricted catalog, not separate anchored catalogs. |
| v1 Lemma 6 canonical cover and joins | Traverse left to right, combine three interval witnesses with the total from prefix sums. A single fully covered canonical block needs only its unrestricted catalog in the JK variants. | Covered blocks never include padding. Partial terminal blocks use the shared fringe scan. Packed and tight are timed as implemented, including their summary cost on full canonical queries. Not the literal SWAT endpoint DP. |
| Sakai Algorithms 1 and 2, both orientations | Keep one bridge pair per complete hull node; merge temporary linked chains. Query canonical pieces by tangency on the implicit hull; reverse prefix view for suffix densities. | Dyadic block lengths; zero-based code and iterative cover enumeration. No full-size hull list per level and no repeated scan for the deletion point. |
| Sakai Algorithm 3, deletion tree then length buckets and envelope | Enumerate nonempty deletion vertices; keep max raw sum per length with earliest start and upper envelope; seed the best singleton. | Do not collapse nodes with equal thresholds. Use signed buckets with an explicit missing-record convention, and no length-zero competitor or positive raw sum filter. |
| Domain and correctness | `positive` uses only α > 0 (both papers' shared domain); `zero` checks v1 at α = 0 separately. Other profiles exercise all-real-compatible signed rational examples. | Earliest start, negative prices, cutoff, memory layout and padded topology are extensions/implementation choices, not required by the source. |

### Why the Sakai adaptation retains canonical winners

For a block, choose a position attaining its minimum prefix or suffix
average μ. If α < μ, the full block uniquely beats every proper subsegment:
what was removed is a nonempty prefix or suffix with positive adjusted
sum. Otherwise suppose a canonical winner includes a position selected by
a minimizing prefix. The adjusted part of that winner up to and including
the position has sum ≤ 0: at μ the chosen prefix sums to zero and the
earlier removed prefix has sum ≥ 0; raising the price preserves the
inequality. Remove that part. If a nonempty segment remains, it is better
or shorter, a contradiction. If nothing remains, the original score is
nonpositive. The suffix case is symmetric.

A canonical winner of length > 1 is positive: if no entry is positive,
the earliest highest singleton wins; if any entry is positive, the
optimum is positive. Thus every canonical winner is either a selected
singleton or a block reached by descending the deletion tree. Grouping
equal-threshold vertices is unnecessary for this enumeration. Including
more valid blocks cannot improve on the actual optimum. There is one
distinct removed position at each internal node, and only linear many
visited nonempty nodes. Two minimum-density queries take O(log² m) per
deletion, plus O(m) time for the signed length buckets and hull. The
forests use O(m) scratch: only the two bridge endpoints per internal
node survive a merge, linked chains lose each deleted vertex once,
and a cover contains O(log m) pieces. Across all nodes this gives the
Sakai-style O(n log³ n) build upper bound, not a demonstrated tight
lower bound. It is not safe to extend the paper's positive bucket
filter to negative α: on `[-5,-4]` at α = −6 it would drop the actual
winner `[0,2)` of score 3.

## Protocol

Linux x86-64, GCC 14.2.0, `-std=gnu++17 -O3 -march=native -DNDEBUG`,
AMD EPYC 9V45, logical CPU 3 on a shared cloud host. The five methods
use fresh processes; order rotates so each occupies every position once
per case. Profile order also rotates and reverses. No cold-cache or
exclusive-core promise. Inputs use signed 32-bit entries and rational
prices; the [exact arithmetic limits](../range/NATIVE.md#use) apply.
Build time excludes generating the input and process startup.
Query time includes encoding each result as a 24-byte binary record, but
not generating the queries, allocating the output vector, checking,
or writing to the pipe. Each profile is
one separate batch on the just-built index. `VmHWM` immediately after
build includes the input, process and allocator, not query batches or
a subtraction from starting RSS. Retained bytes are object plus vector
capacities; for the scan that means the raw array it requires. These
are different metrics.

n = 2¹⁴, 2¹⁷, 2²⁰ across increasing, notched, tent, saw,
flat and random, plus notched/random at 524,289 (almost half padded).
The common cutoff is B = the least power of two ≥ max(1, log₂ N),
where N is the padded length. The raw log records the actual catalog
counts before aliasing, sizes, signs and range lengths.
Files [crossover.cpp](crossover.cpp) and [crossover.py](crossover.py)
give the exact pseudorandom protocol:

| Query batch | Geometry | α | q per index |
| --- | --- | --- | ---: |
| `mixed` | Independently seeded endpoints, sorted | Entry ± 1/3 or exact entry | 32,768 |
| `positive` | Same as `mixed` | Reflect nonpositive numerators to strictly positive | 32,768 |
| `zero` | Same as `mixed` | Exactly zero | 32,768 |
| `short` | Lengths 1–8 | Same signed prices as `mixed` | 32,768 |
| `local` | Lengths 64–512 | Same signed prices as `mixed` | 32,768 |
| `full` | [0,n) | Same signed prices as `mixed` | 32,768 |
| `nearfull` | [1,n−1) | Same signed prices as `mixed` | 32,768 |
| `small` | Prefix of `mixed` | Same as `mixed` | 1,024 |

For n = 2²⁰ and B = 32, `full` has a one-block cover and
`nearfull` has 28 canonical blocks plus two short fringes. Their lengths
differ by only two; length alone does not predict index query time.
The timed scan uses the whole short/local batch and the first 128 exact
queries of each other profile. All index outputs agree **byte for byte**
with one another, with those scan prefixes and with independent untimed
scans of up to eight queries per batch. The main run checks 23,040,000
answer records per index across cases and repetitions. The `mixed` digests also match the
historical [native workload](native.json) on all selected cases. A shared
generator and byte agreement do not certify the structures' asymptotics:
the [separate tests](../tests/range_baselines.cpp) check the lower hulls
against all competing endpoints, canonical summaries and ties against
enumeration, and long signed and overflow cases against independent
Kadane recurrence. They include the five threshold examples of v1
Figure 2, below and exactly at each switch.

## Results and crossover

At n = 1,048,576, B = 32, and q = 32,768. Each cell below shows
**median build seconds / median query µs**, except the last two columns,
which report query-only medians measured in the shared **strictly positive**
domain. Per-trial sums are analyzed separately rather than adding medians.

| Family | Packed mixed | Tight mixed | JK-linear mixed | JK-Sakai mixed | Packed α > 0 | JK-Sakai α > 0 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| increasing | 0.733 / 5.79 | 0.438 / 5.15 | 0.643 / 5.15 | 4.103 / 4.97 | 6.53 | 5.04 |
| notched | 1.409 / 13.97 | 0.563 / 13.58 | 0.705 / 4.62 | 4.060 / 4.34 | 14.26 | 5.95 |
| tent | 0.839 / 7.37 | 0.400 / 4.43 | 0.881 / 6.48 | 4.507 / 5.50 | 6.93 | 6.15 |
| saw | 0.580 / 9.06 | 0.365 / 14.28 | 0.703 / 7.25 | 3.278 / 7.68 | 8.93 | 7.06 |
| flat | 0.309 / 2.05 | 0.271 / 1.09 | 0.258 / 2.23 | 2.866 / 2.41 | 1.98 | 2.11 |
| random | 1.020 / 15.14 | 0.875 / 2.67 | 0.860 / 4.29 | 2.126 / 4.63 | 12.67 | 3.61 |

**Retained MiB / maximum observed build HWM MiB**, same trials:

| Family | U records per input entry | Packed | Tight | JK-linear | JK-Sakai |
| --- | ---: | ---: | ---: | ---: | ---: |
| increasing | 16.000 | 45.95 / 168.8 | 73.75 / 153.0 | 330.00 / 338.1 | 330.00 / 336.1 |
| notched | 15.062 | 88.76 / 281.4 | 190.75 / 395.4 | 311.25 / 439.7 | 311.25 / 437.8 |
| tent | 15.500 | 46.74 / 185.6 | 76.09 / 165.9 | 320.00 / 454.1 | 320.00 / 450.1 |
| saw | 8.996 | 41.74 / 89.9 | 53.71 / 104.2 | 189.93 / 267.9 | 189.93 / 267.8 |
| flat | 0.125 | 22.41 / 43.9 | 10.25 / 26.9 | 12.50 / 27.6 | 12.50 / 47.7 |
| random | 0.630 | 32.54 / 58.4 | 17.14 / 30.9 | 22.59 / 41.4 | 22.59 / 47.7 |

* **Space depends on density, not just n.** Packed uses 3.51–7.18×
  less retained storage than either JK variant on the four dense
  maximum-size families, with 1.56–2.98× lower maximum HWM versus
  JK-Sakai. Flat and random favor tight or JK for retained storage.
  On increasing/tent, tight has less build HWM than packed despite
  having a larger retained index. For example, on notched the median
  post-build process RSS is 191 MiB packed, 214 MiB tight and 317 MiB
  JK-Sakai; that is neither the retained-capacity metric nor the HWM.
* **A build win need not be a query win.** At maximum n and q, packed wins
  build+queries against JK-Sakai on all 30 pairs in both mixed and
  positive profiles. Against JK-linear, its paired median build+query
  time is higher on all six positive families. Using the same linear
  local builder changes the conclusion. Query-only medians favor
  JK-Sakai on five of six in both profiles. Some pure-zero and
  nearly-full shapes favor packed, so the query ratio is not universal.
  These bounds are not evidence of a factor log n in measured time.
* **Alignment and short ranges.** On notched, the full-range U-only
  JK-Sakai query is 0.31 µs, versus 3.98 µs when only the first and
  last elements are omitted. Packed gives 4.06 and 7.38 µs on those
  profiles. For lengths 1–8 the unindexed scan needs 0.023–0.043 µs
  at maximum n, compared with 0.68–5.77 µs packed, with no build to
  amortize. Even on the 64–512-element profile the scan's medians
  (0.41–0.96 µs) beat each index on all six families at maximum n.
  The packed implementation runs the root search even for tiny ranges;
  a short-range scan fast path is plausible but not evaluated here.
* **Signs differ by family.** Mixed is the original query generator, not
  a 50/50 sign mixture: only 98,346 of 655,360 distinct mixed queries
  in this suite are negative. At maximum n, all increasing/notched/tent
  mixed prices are strictly positive. All 32,768 positive-lane queries
  are positive regardless of family. Timing those lanes separately avoids
  conflating the original nonnegative problem with the signed extension.

### First win, last win, or no stable crossover

For a fixed workload let `B` be build seconds and `t` be seconds per query
in the timed batch. Packed wins on modeled time at Q iff
`B_packed − B_ref ≤ Q · (t_ref − t_packed)`. If packed builds slower but
queries faster, it wins **after** the break-even. If it builds faster
but queries slower, it wins **until** the break-even. When both phases
favor one method there is no positive crossover in that direction.
Evaluate each pair separately. The table shows medians and full observed
ranges for consistent signs, not confidence intervals. If the sign
changes among trials, no stable crossing is quoted. The model assumes
the same mix and stationary query cost, and does not forecast large-Q
cache behavior or a different machine.

| n, family and profile | Packed vs | Modeled Q* (range across five pairs) |
| --- | --- | ---: |
| 16,384 notched mixed | JK-Sakai | **until 9,143** [4,999–12,572] |
| 131,072 notched mixed | JK-Sakai | **until 106,729** [66,181–253,217] |
| 1,048,576 notched mixed | JK-Sakai | **until 292,146** [216,623–370,097] |
| 1,048,576 notched positive | JK-Sakai | **until 377,452** [213,413–499,215] |
| 1,048,576 random mixed | JK-Sakai | **until 106,958** [59,355–130,533]; packed retains more |
| 1,048,576 notched mixed | JK-linear | **no time win**; packed retains less |
| 1,048,576 random mixed | Tight or JK-linear | **no time win**; packed retains more |
| 1,048,576 increasing nearfull | Tight | **after 218,687** [190,076–295,296] |
| 1,048,576 saw mixed | Tight | **unstable** in the 32,768-query trial pairs |

The small notched case confirms the direction without extrapolation:
the packed/JK-Sakai median total is 17.19/25.20 ms at q = 1,024 and
80.86/49.83 ms at q = 32,768. This does not make packed the fastest
method overall at either q. At maximum notched, packed/JK-Sakai
mixed per-query ranges are 12.49–17.35 / 4.00–6.13 µs. Saw's corresponding
ranges for packed and tight overlap (7.77–17.45 / 9.38–22.03 µs),
which is why we do not report the ratio of their median times as a
universal crossover.

Two matched spot checks use the same generator, index code and CPU.
On notched at exactly 128 queries, scan took 0.885 ms versus 13.66 ms
packed at n = 16,384, and 58.33 ms versus 1,349.59 ms at n = 1,048,576
(median totals). With both methods timed on the **same 128 queries**,
the projected scan-to-packed crossings are about 2,477 [2,235–2,858]
and 3,124 [2,994–4,968] queries respectively. These are projections
from broad-window samples, not verified switching points. We do not
use unequal-sized scan prefixes in the crossover table above. The
short/local scan batches already match the corresponding index batches.

To check the high-Q side on maximum-size saw, we separately timed
131,072 mixed queries for packed and tight in six order-balanced pairs.
Their medians were 2.297 and 2.514 seconds including build, and packed
won four of six pairs, versus one of five at 32,768 queries. The
paired high-Q threshold ranged from about 4,500 to 4.35 million;
this is evidence of a workload crossover but **not** a precise
switching rule. See [spot trials](crossover-spots.json) for all values.

There is no observed **n-only** crossover. Use an unindexed scan
for a handful of queries or tiny windows, consider tight explicit
catalogs when they fit and throughput dominates, and prefer packed
storage for dense input under a resident-size constraint. The
absolute build budget also matters: a memory saving in the returned
structure does not guarantee a smaller transient allocation. If every
query is the entire array, use the [fixed-array solver](README.md)
rather than either general-range index.

## Reproduce

From the result directory on little-endian Linux, with GNU Make,
GCC and Python 3. Use an allowed logical CPU number on your host.

~~~sh
make range-baselines-check
make range-baselines-full
make build/range-baselines-san
build/range-baselines-san --full  # on hosts where LeakSanitizer can run
python3 bench/crossover.py --check                         # validate raw log, not timings
python3 bench/crossover_spots.py                           # matched 128-query results
python3 bench/crossover.py --report mixed                 # matched index crossovers
python3 bench/crossover.py --report positive
python3 bench/crossover.py --replay --case 1048576 notched --cpu 3
python3 bench/crossover.py --record build/crossover-new.json --cpu 3
python3 bench/crossover_spots.py --record build/crossover-spots-new.json --cpu 3
~~~

The [main raw log](crossover.json) and [spot log](crossover-spots.json)
retain timings, capacities, peak and
post-build resident memory, workload metadata, orders, source hashes and
answer hashes. A replay compares **answers**, not historical timings.
In the general report, the scan entry for a profile other than short/local
uses a 128-query prefix and must not be read as a matched crossover. Use
the separate spot report for that control. No judge submission, third-party
source reuse or comparison to an unknown submission is involved.
