# A guarded explicit alternative to the packed range index

**Experimental and opt-in.** [`HybridIndex`](hybrid.hpp) keeps one index,
not two. Try explicit catalogs for sparse inputs. Use them only when
both the allocated payload and **total** search work over any query
cover have a certificate. Otherwise discard the attempt and use the
packed cascade. The original `omss::Index` and its benchmark sources
are unchanged. This is for arbitrary ranges at rational prices, not
the [whole-array KOI application](../contest/).

~~~cpp
#include "range/hybrid.hpp"
int main() {
    omss::experiment::HybridIndex index({4, -3, 1});
    auto a = index.query(0, 3, {1, 2});  // [0,1), score 7/2
    return a.i != 0 || a.j != 1 || a.score != 7;
}
~~~

## Why the gate is necessary

A linear **total** endpoint budget does not imply logarithmic search
work. For example, an unaligned suffix of a complete tree can cover
one sibling block of each size 1, 2, 4, …, N/2. Those blocks can have
only O(N) total candidate counts but their log sizes sum to Θ(H²)
when H = log₂ N. A small average catalog size is also not a valid
per-query upper bound. The probe cap below is a sufficient certificate
for the indexed tree's actual catalog sizes, not a heuristic average.

At a complete node v, set w(v) to the sum of ⌈log₂ k⌉ for the catalogs
searched there, where k is one catalog's number of records. A one-entry
catalog costs zero comparisons. Identical unrestricted and anchored
catalogs share both the record list and the corresponding search.
Bisection maintains an interval of candidate ranks; one comparison
reduces that width to at most its ceiling half. C++ computes ⌈log₂ k⌉
as the binary width of k−1. This bound works for every price, including
a breakpoint: equality keeps the later, shorter witness.

Let p(v), s(v), a(v) bound the sum of w over the emitted canonical
nodes for any prefix, suffix or arbitrary query of v. At a terminal
node use p = s = a = w. A partial terminal node does no bisections.
At a fork v with children L, R:

~~~text
p(v) = max(w(v), p(L), w(L) + p(R))
s(v) = max(w(v), s(R), s(L) + w(R))
a(v) = max(w(v), a(L), a(R), s(L) + p(R))
~~~

A full cover stops at that node. A crossing prefix covers all of L
and a prefix of R, and symmetrically for a suffix. An arbitrary
crossing consists of a suffix of L and a prefix of R. The maxima may
overcount a two-child cover when the full parent would stop early,
which is safe. For instance, `a(v)` is never less than either child's
bound, so exceeding the limit at a child already permits rejection.

The default gate accepts only when `a(root) ≤ 24(H+1)` and the endpoint
pool has at most `4n` 32-bit entries. A node stores one length per
prefix/suffix record and two endpoints per non-aliased unrestricted
record. The cap is checked before appending. The prefix array, node
headers, local scratch and possible compaction copy are **not** part
of that endpoint cap. The two policy constants are configurable
within [0,32] independently of n; zero stored words per item skips
the attempt. Allocation failure propagates normally; it does not
trigger fallback.

### An early rejection only

For N ≥ 16,384, optionally inspect the first and last fully present
aligned blocks of width N/64. If the sum of the three local catalog
counts in **either block** exceeds one quarter of that block's length,
choose packed immediately. This uses at most N/32 input positions
across the two local passes. It is just a deterministic density
heuristic, selected in a pilot on the original synthetic families.
A sparse pilot cannot authorize anything: a dense interior still
must pass the exact endpoint and probe gates. It can cause an
unnecessary fallback, and the density heuristic is not tuned or
claimed optimal for production workloads.

## Three packed query routes

1. **Short scan.** If the range length is at most B (the native terminal
   width), scan it directly using the existing prefix values. This
   removes the initial cascade search for tiny windows. At each end
   reset a nonpositive current suffix, including zero, so ties use
   the latest start and therefore the shortest suffix. Among distinct
   ends, keep the earlier start when score and length tie.
2. **One aligned block.** For a dyadic complete block longer than B, read
   only its unrestricted catalog (or its anchored alias). One indexed
   node access, a local rank count and one binary search suffice.
   Do not compute the prefix and suffix summaries merely to discard them.
3. **General cover.** Keep the original root bisection and bridge logic,
   optionally narrowing the root search with a stored key every 64
   positions (at least four samples to enable it). If x keys pass,
   precisely ⌊x/64⌋ sampled keys pass: a sample at (j+1)·64−1 passes
   iff (j+1)·64 ≤ x. The remaining search interval is
   [64⌊x/64⌋, min(root length, 64⌊x/64⌋ + 64)]. It includes all possible
   boundary counts even at repeated equal keys and in a partial final
   group. Sample bisection is logarithmic, then at most seven native
   root probes remain. All child steps still use the same bridges.

The explicit mode uses the same short and aligned guards. Other
queries traverse an ordinary cover with its admitted probe budget.

## Worst-case bounds and what is verified

Let N = 2ᴴ be the padded length, n ≤ N < 2n, and 1 ≤ B ≤ 2(H+1).
At most two terminal blocks are partial, so total fringe scans are
O(B). At each depth only the two boundary paths can be partial.
Their siblings account for all full-block visits. Hence there are
O(H+1) visits and joins, irrespective of how a price ranks in the
catalogs. Add the proved comparison cap for explicit mode, or the
original cascade and one root search for packed mode. Both yield
**O(log(n+1)) worst-case** query time. Short and aligned routes obey
this bound on their own; there is no independent bisection at every
covered node on an unguarded sparse average.

One complete speculative attempt processes at most N entries in the
sum of widths per level. Each node creates its ordinary catalogs by
linear passes and releases them before descending. A stopped attempt
costs no more. The retained arena has at most a fixed multiple of n
words; during accepted compaction both endpoint buffers can be live.
The prefix table and headers are linear, and at most one node's
O(N)-bounded local scratch and O(H) stack frames are live at a time.
On rejection the candidate's prefix table, arena and headers are
destroyed **before** any packed allocation. The pilot, compaction
and prefix setup add O(n) work and cells. Root samples add O(N)
slots and can be created by O(N) constant-probe key reads after packing.
Thus the composed exact-real and word-RAM construction takes
**O(n log(n+1)) deterministic work and O(n) peak words including
scratch**, under the [packed index contracts](../formal/RAM.md).
It does not rely on an expected bound for a classifier.

[Lean](../formal/FormalResearch/Discrete/OffsetHybridBudget.lean)
checks the simultaneous prefix/suffix/arbitrary certificate, bisection
widths, sample count and bracket, and actual visited-width/temporary
recurrences for stopped construction. `attempt_then_fallback` composes
that meter with the supplied packed phase; `account_addons` separately
adds uniform linear costs for setup, pilot, compaction and root
samples. These are charged mathematical schedules, **not** a
refinement proof of the C++ or a claim that the numeric caps bound
RSS or CPU instructions. The original [end-to-end range theorem](../formal/RAM.md)
does not depend on either adaptive policy or measured results.

[Native regression tests](../tests/hybrid.cpp) enumerate trimmed
weighted covers independently of the gate; they check both caps,
both shortcut branches, long and padded inputs, equal and neighboring
rational offsets, signed extremes, and a dense interior that the
pilot misses. Answers are compared with literal enumeration or a
separate linear recurrence. The established native and comparator
tests remain in place.

## Measurements

The five controls are the original packed and tight explicit references,
packed with just the two shortcuts (`fast`), then with root samples
(`sampled`), then the whole adaptive choice (`hybrid`). This compares
paired increments; a difference between hybrid and tight includes the
shortcut and layout differences, not just the gate. There is no
pilot-disabled timed control. The older Jo–Köppl timings are [separate](../bench/CROSSOVER.md):
the new runner checks their answer digests, not their execution time.

All 20 earlier workload cases and two additional 131,072-entry cases
use eight profiles, five order-rotated fresh processes per method,
and 32,768 queries per profile except `small` (1,024). The two extra
inputs are a dense monotone **island** in a flat background (both pilot
blocks flat) and **shifted**, a different full-width random seed not
used in the density pilot. Every method's score and both endpoints
are byte-compared and match the earlier inputs' archived digests.
Each profile also has untimed independent scans. Build RSS is the
maximum process high-water through construction (including input,
not query batches); retained bytes are the object and allocated
capacities. Time includes answer encodings but not output or
verification. [Protocol](../bench/hybrid.py) and [raw trials](../bench/hybrid.json)
give all values. GCC 14.2.0, Linux x86-64, `-O3 -march=native -DNDEBUG`,
AMD EPYC 9V45, logical CPU 3 on a shared host.

### What was faster, and under which workload?

At $n=2^{20}$, the table gives median **build / average query /
build + 32,768 mixed queries** in ms / µs / ms. The combined column
uses each run’s actual sum before taking the median. Memory is shown
separately as **retained / maximum build RSS** in MiB.

| Input and adaptive choice | Original packed time | Guarded hybrid time | Tight explicit time | Packed memory | Hybrid memory | Tight memory |
|:---|---:|---:|---:|---:|---:|---:|
| Flat, explicit | 330 / 2.51 / 420 | 269 / 1.26 / 335 | 298 / 1.06 / 324 | 22.41 / 43.9 | 10.25 / 27.0 | 10.25 / 26.9 |
| Random, explicit | 1,053 / 18.77 / 1,622 | 878 / 3.40 / 990 | 946 / 3.07 / 1,032 | 32.54 / 58.4 | 17.14 / 30.8 | 17.14 / 30.9 |
| Increasing, fallback | 876 / 7.96 / 1,156 | 988 / 5.81 / 1,176 | 554 / 8.78 / 842 | 45.95 / 168.8 | 46.45 / 170.5 | 73.75 / 153.0 |
| Notched, fallback | 1,770 / 20.15 / 2,430 | 1,559 / 14.15 / 2,156 | 849 / 20.54 / 1,549 | 88.76 / 281.4 | 89.70 / 272.6 | 190.75 / 395.4 |
| Tent, fallback | 877 / 10.78 / 1,227 | 885 / 7.41 / 1,113 | 496 / 12.69 / 980 | 46.74 / 185.6 | 47.26 / 187.2 | 76.09 / 165.9 |
| Saw, fallback | 676 / 12.13 / 1,155 | 697 / 9.93 / 1,076 | 373 / 16.95 / 926 | 41.74 / 89.9 | 41.76 / 90.0 | 53.71 / 104.2 |

- **Sparse envelopes.** The gate chose explicit in 8 of 22 cases,
  all flat or random (including the independent seed and padded
  random). At the largest size, flat used 0.25 endpoint entries per
  item and 60 of 504 allowed probes; random used 1.97 and 344.
  The hybrid beat packed on both phases in all five maximum-size
  mixed trials of each; for random the query means ranged from
  2.36–4.86 µs vs 15.61–22.66 µs. Their margins against tight
  were far smaller and not consistently in the same direction.
- **Dense envelopes.** The early pilot stopped 13 attempts. It
  missed the dense island, where the endpoint cap stopped the full
  attempt near 4n entries. The island built in a median 67.46 ms
  and peaked at 16.2 MiB with the hybrid, vs 57.06 ms and
  15.3 MiB with direct sampled packing. Rejection has a real cost.
  With tight explicit, which does not promise either cap,
  the four largest dense cases all built and answered 32,768
  mixed queries faster by median than the hybrid, though
  they also retained more. Tight can have lower *build* RSS
  despite retaining more (increasing and tent here).
- **Shortcut vs general query.** On largest notched, the
  1–8-element profile fell from 8.51 µs to 0.098 µs per query
  with `fast`, lower in all five pairs. Tight still had faster
  total time at that query count due to preprocessing. For
  largest random, `fast` reduced the full-block query median
  from 0.396 to 0.233 µs; its almost-full `(1,n−1)`
  median rose from 6.10 to 7.51 µs. Similar length is
  not similar traversal: only the aligned full block takes the
  one-catalog route. The root-sample control added 0.94 MiB
  on largest notched and reduced mixed query means in all
  five pairs (`fast` 18.93–25.80 µs, `sampled` 12.36–15.77 µs).
  The gain did not generalize to every shape (e.g. tent). The
  local 64–512-element and `positive`/`zero` profiles, with
  their signed, positive-only or zero offsets, are in the raw log.

**Build/query crossover.** In each pair use build time `B` and the
per-query time `t` of the stated batch. If the hybrid is slower
to build but faster to query, the linear projection is
`Q* = (B_hybrid − B_ref) / (t_ref − t_hybrid)`.
For largest notched mixed vs tight, all five signs agree: the hybrid
loses at the measured 32,768 queries and a projected crossover is
269,000 (range 108,000–297,000). For largest tent, it is 49,000
(37,000–520,000). These are projections, not observed thresholds
or statistical confidence intervals. At 1,024 random queries
the hybrid median total was 884 ms vs 1,073 packed and 952 tight.
The two phases favored hybrid over packed in all five mixed pairs
for both random and flat, so no positive crossover is needed there.
Against tight as a reference, mixed random pairs include both
consistent wins and high-Q reversals; there is no stable Q*.
In general, if one method wins both phases use the measured
dominance, and when signs vary report the variance rather than
a single crossing. This is a restricted Pareto result, not a
recommendation to change the default or a new timing claim about
the published Jo–Köppl structures.

## Reproduce

~~~sh
make hybrid-check
make hybrid-full
make build/hybrid-san
build/hybrid-san --full
python3 bench/hybrid.py --check
python3 bench/hybrid.py --report mixed
python3 bench/hybrid.py --replay --case 1048576 notched --cpu 3
python3 bench/hybrid.py --record build/hybrid-new.json --cpu 3
~~~

The records are synthetic, use a single compiler/host and do not select
an application default. Open questions include workload-guided mode
selection, shallow gates that avoid a false-sparse attempt, variable
sample spacing, and a per-subtree mixture with a proved aggregate
bound. We have not performed a broader real-workload or multi-platform
performance study. No novelty is claimed for portfolio selection,
short-range scanning or sampled binary search as general techniques.
