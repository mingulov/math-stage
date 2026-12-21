# A charged RAM proof for arbitrary ranges

**Start at [RAM.range_index](FormalResearch/Discrete/OffsetRAM.lean).** Given only
a real input `x` and length `n > 0`, it constructs an index **before** the query is
known. Write `L = 1 + ⌊log₂ n⌋`, `H = ⌈log₂ n⌉` and `N = 2ᴴ`. The theorem gives:

| Quantity | Checked upper bound | Interpretation under the contracts below |
| --- | ---: | --- |
| Build | 5632 n L | O(n log(n+1)) deterministic work |
| Retained | 3776 n | O(n) words including the prefix sums |
| Peak during construction | 6624 n | O(n) words **including** the output and temporary storage |
| One query | 1431 L | O(log(n+1)) worst case, not amortized |

For **every** `0 ≤ l < r ≤ n` and real α the query returns the exact adjusted
sum and the shortest, then earliest, nonempty maximizing interval in `[l,r)`.
`Wire.Correct` quantifies over all competitors and refers to the original
entries, not to the catalog or to an assumed oracle. No sign restriction on
α, tie-free assumption, supplied layout or power-of-two input is required.

The numbers are **normalized phase units**, not instruction counts, byte
estimates or predictions of running time. A time unit permits a fixed,
input-independent number of the operations below; a space unit is a
bounded-size record. Logical lists and immutable functions in proofs
describe contents. Evaluating these Lean expressions literally, including
enumerations in `Words.owner` or repeated indexing into lists, would not
implement the schedule. The conversion of units to RAM operations and
cells is an explicit modeling assumption. The proof does not verify a
compiler, allocator or the [separate C++ implementation](../range/NATIVE.md).

## Primitive contracts

1. **Scalars.** One exact real per cell; constant-time arithmetic, division
   and comparison, including real arithmetic with integer lengths. A prefix
   access is one indexed load after clamping. No bit operation or address
   extraction on reals. A constant number of Θ(H+1)-bit integer words hold
   a coordinate, path plus length, counter, address or fixed header. Use
   ordinary integer arithmetic including quotient and remainder, comparison,
   shifts, masks and bounded-word slices. Integer intermediates are
   polynomial in N (including `4^H`, bit positions, and products of word
   widths); this is not a claim about a fixed 64-bit implementation.
2. **Arrays and passes.** Contiguous arrays permit constant-time indexed
   reads and single-owner updates, with linear allocation/initialization.
   A stack cell, sampled row, constant-arity merge cursor, or recursion frame
   uses a bounded record. Passes charge per input item, output bit, push,
   pop or bucket update. Arrays are not copied on update. A previous arena
   state is not an alias retained by a caller. Traversal, reversal, and
   materialization cost linear work and at most linear temporary records.
   Temporary storage can be released at the specified phase boundaries.
3. **Bit vectors.** With `b = ⌊√(4H)⌋+1` and `w = b²`, build a tape on M bits
   in O(M+1) deterministic work and O(M+1) temporary cells. This includes
   padding, zeroing allocated words, constructing the select directory and
   handling M=0. The contents contract is `Words.pack b xs`. A bit, prefix
   rank, zero-based select and a window of at most w bits take O(1)
   worst-case time. Rank clamps at the length; missing select returns the
   length. A single shared O(N)-time, O(N)-word setup is allowed, **not one
   per node**. The output capacity is counted independently of build scratch.
4. **Short strings.** A field, route or clipped path of O(H+1) bits is a
   bounded word tuple. Prefix clipping, bit-order conversion, popcount and
   select within such a tuple are constant-time primitives. Alternatively
   tabulate chunks of ⌊H/2⌋ bits (bounded H by direct cases): even a table
   built in O(2^(H/2) (H+1)²) time and space is O(N). There are constantly
   many chunks. **Do not** tabulate all w-bit strings; w can exceed H.

[Assembly.Builder](FormalResearch/Discrete/OffsetAssembly.lean) isolates
the tape constructor. For a uniform k its output must agree with the
specified tape and both its time and temporary cells must be at most
`k·(M+1)`. [RAM.range_with_builder](FormalResearch/Discrete/OffsetContract.lean)
sums the supplied charges on the **actual streams**, conservatively charging
the builder a second time on top of the normalized bounds. Build and peak
are then bounded by the table above times `1+k`. The contract is not a
claim that Lean's definitions of `raw`, `packet` or `group` run in linear time.

A way to realize that interface is to stream the input once into words,
rank boundaries and a temporary vector of one positions with an end
sentinel. Group spans and short-group offsets are then differences of two
indexed positions. For a long span store the w ordinal positions. In a
short group initialize exception slots with the default packet (subgroup
zero); scatter a packet only for a long subgroup. `Words.separated` proves
such writes cannot collide. For a partial group, all missing positions are
the sentinel: broadcast that repeated tail with a precomputed field mask
and multiplication, then overwrite the live fields. In particular a tiny
or empty tape does not need a loop over w padding bits or b absent heads.
A full group costs O(w) plus its allocated pool; the last incomplete one
costs O(live ordinals + 1) plus its pool, except for a wide group whose
span already exceeds w². Spans telescope. This paragraph describes the
primitive implementation, **not** a checked execution time of it.

## Construction and peak memory

* [Build](FormalResearch/Discrete/OffsetBuild.lean) shares one block solver
  across all consumers. For m = 2ʰ leaves the unrestricted solver costs
  at most 25m phase units (density and Cartesian stacks, length buckets,
  envelope and packing); the two anchored envelopes at most 7m each.
  The three local catalogs have at most 3m entries in total. The two
  child lists together have at most 6m rows; the output has at most 6m.
  Pair choices, four stable two-way merges, origin numbering and masks
  require only fixed passes over those lists. A local route descends
  one edge per emitted path bit, plus one final test per winner.
* [Scatter](FormalResearch/Discrete/OffsetScatter.lean) proves that a single
  pass produces exactly the within-bin fields and directory of the logical
  specification. [Queues](FormalResearch/Discrete/OffsetQueues.lean) refines
  the pass to a cached count and a stack per bin. A row at position i with
  nonempty shallow path p of depth d reads the prior count and prepends
  its slot to `(p, ⌊i/4ᵈ⌋)`. Deep and local rows need no bin. Allocate one
  flat path table and one contiguous bin array per live path. Use the
  preorder formula below for the path index. `valid_address` covers the
  partial last bin. `counters_paid` charges even empty bins to markers.
  Reverse each stack once, not once per row. Traversing the path table
  and appending its entries in preorder writes each entry once.
* [Assembly](FormalResearch/Discrete/OffsetAssembly.lean) proves that one
  linear pass with setup per vector costs `bits + 15 + 2·directories` at a
  node. This includes all masks, crossings, delimiters, data, promotion,
  and both streams per origin. `step_cost` uses the proved 137m raw bits
  and fewer than 2m directory entries: total ≤1400m. This budget includes
  temporary bit/field materialization and rank/select construction.
* [Arena](FormalResearch/Discrete/OffsetArena.lean) reserves 2N−1 slots and
  writes in postorder. `fill_ok` proves that exactly the designated blank
  interval is replaced by the corresponding flat preorder image. No full
  unpacked tree or global list of augmented catalogs is built. At a fork
  retain the left child's **root rows only** during the right build. Keep
  both child roots while producing the parent, then discard both.
  [Schedule](FormalResearch/Discrete/OffsetSchedule.lean) proves the transient
  recurrence, writing `u,v` for the two root lengths and z for local ticks:

  ~~~text
  work = 1 + workL + workR + z
  peak = 1 + max(peakL, u + peakR, u + v + z)
  ~~~

  Each stage may hold a bounded record for every one of its ticks until
  return, including the exported rows. No child scratch other than the
  specified rows survives a return. This gives ≤1401(H+1)N work and
  ≤1407N temporary units. The final peak additionally reserves all packed
  output, the input, prefix passes, blank slots, sizing and shared setup.
  Applying n ≤ N < 2n and H ≤ L gives the displayed bounds.

## Retained arrays and access

[Raw words](FormalResearch/Discrete/OffsetWordBits.lean), [fixed fields](FormalResearch/Discrete/OffsetWordFields.lean),
[groups](FormalResearch/Discrete/OffsetWordGroups.lean) and [tapes](FormalResearch/Discrete/OffsetWordTape.lean)
check bit reads, two-word windows, rank and select against the Boolean
semantics. A select group has w consecutive ones, a subgroup b. Long groups
store positions; sparse exceptional subgroups in short groups have their
own packets. `scale_ok` gives 4H ≤ w ≤ 16(H+1) and packets of at most
128(H+1) bits. [Stream widths](FormalResearch/Discrete/OffsetWordStreams.lean)
bound every actual route and 4d-bit origin field.

For one tape, `w · cells ≤ 9M + 16w` including headers, rank boundaries
and exception arrays. [Capacity](FormalResearch/Discrete/OffsetCapacity.lean)
sums actual arrays, even empty tapes. At most 137(H+1)N logical bits,
2N−1 nodes and 5N directory entries yield ≤1877N cells, before shared
setup, prefix sums and outer header. Unlike counting bits alone, this
includes per-stream alignment and auxiliary storage.

[Address](FormalResearch/Discrete/OffsetWordAddress.lean) and
[layout](FormalResearch/Discrete/OffsetWordLayout.lean) justify direct
preorder access to both trees. From a height-h node, a path of depth d
advances the array position by `zeros(path) + code(path) · 2^(h+1−d)`,
where code is the binary path value, first edge most significant. The
block base advances by `code(path) · 2^(h−d)`. No descent proportional
to d is used in the query.

## Query

[Reader](FormalResearch/Discrete/OffsetReader.lean) and
[Compare](FormalResearch/Discrete/OffsetCompare.lean) refine each packed
read to its `Wire` counterpart. [Tariffs](FormalResearch/Discrete/OffsetTariffs.lean)
charges both delimiter selects, the window, optional shallow lookup with
two selects, the origin jump, source bits and rank, and up to two adjacent
witnesses. Each witness may require a separate home jump, crossing-length
rank and start select. The price uses four prefix reads. A field test
outside the stream fails, including a possible second bridge probe.

[Traversal](FormalResearch/Discrete/OffsetTraversal.lean) counts the comparisons
actually attempted in the root bisection and each bridge. Each visited child
uses one rank and at most one promotion select followed by at most two key
tests. Full covers read three winners; a split joins two summaries with four
pairwise choices. The report pays for the final score. The charge is at most
`2 + 49·(H+3) + 246·(4H+1) + 3`, using the previously checked root fuel and
visit bounds. It is not a count of visits alone. The traversal needs only
a root-to-leaf stack of bounded frames in addition to the retained image.

The [reproduction commands](README.md#run) cover all modules and the
transitive axiom audit. There is no inference about the memory or speed of
the standalone KOI score solver, which never needs this range index.
