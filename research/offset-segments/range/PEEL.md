# Native primitives for the unit-duration candidate tree

`peel_geometry.hpp` accepts the same bounded integers and rational query prices
as [the archived index](NATIVE.md). It works on inclusive prefix vertices
0 through n; it is not the archived packed index. One public call returns a
directional extremum (with explicit earliest/latest tie choice). The other
finds a minimum boundary average among both sides and all interior vertices
in a supplied run. To handle two separated retained runs call it once on
each, then compare the slopes. No scan or interval oracle is called by
either operation.

At each complete dyadic block of d vertices, keep two rank-selectable
convex chains. Adjacent children share unchanged subtrees; clipping creates
only O(log(d+1)) cells. The merge locates a common supporting tangent by
searching each child's edge slopes. For every comparison between slopes of
the perturbed heights ±Y(i)+εi², compare the ordinary cross-products first.
Only at equality compare the two endpoint-index sums. This implements the
formal infinitesimal without constructing perturbed ordinates. Collinear
vertices along an original extremal face are retained in increasing order:
either end of a tied face can be returned. Query arithmetic is unperturbed.
An input or price at its documented integer limit requires no floating point:
prefix differences fit signed 64 bits; the height products and slope
cross-products fit signed 128 bits.

A rank selection descends at most the height of the dyadic block; unary
nodes may be skipped. At most O(log³(d+1)) operations are used per merge.
Summing over the complete tree gives O(n) build work and O(n) words
including copies; growable-vector capacity overhead is geometric.
An interval of m vertices contributes at most two canonical blocks per
height and stops as soon as the endpoints meet. A primitive query costs
O(log³(m+1)) worst case, independent of the ambient n. These are bounds
for the geometric primitives, not an end-to-end bound for the new index.

From the result root run `make peel-geometry-check` and
`make peel-geometry-sanitize`. The independent tests directly compare
inclusive extremal vertices and verify every returned tangent's
attainment and both inequalities on every vertex. They cover all ternary
arrays through length six, flat and monotone paths, alternating 32-bit
limits, near-capacity boundaries and extreme rational prices.

## Complete candidate tree

`peel_tree.hpp` constructs all 2n−1 ordered nodes from the raw input.
Every internal node has both child IDs, its attaining cut, the peeled side and
an exact critical slope; each leaf contains one actual item. The structure
does not store a table of cut answers for every possible interval.
Implementation follows the two-slab recursion in the paper. A successful
trace moves between levels by four pointers and a tail splice, never by
copying its elements; a failed test rechecks until its first invalid record,
corrects the split on the omitted middle, and leaves descendants to the top
driver. Unbalanced output uses an explicit stack. The O(n) construction
bound comes from the scale and failure accounting in the manuscript, not
from timing. Node and trace counts, comparisons, probes, splices and failed
validations are exposed separately. The heap counter is a conservative
capacity bound, excluding allocator metadata, input, and machine stack;
it is not a measured process peak.

Run `make peel-tree-check`. The independent checker validates every internal
cut against both literal boundary averages on every interior vertex and
checks the entire ordered tree. The 3,384-array panel includes all ternary
arrays through length seven, adversarial combs and sizes around 32, 128 and
2,048 (the first three top-level thresholds). The exhaustive certificate
scan is test-only. This component constructs the candidates; it does not by
itself provide a logarithmic-time query.

## Whole chronological index (arbitrary queries)

`chronological.hpp` implements the signed unit-duration index of Sections 6–7.
Use `omss::chronological::Index x(row); auto a=x.query(l,r,{num,den});`.
The argument and result contracts are those of [the archived index](NATIVE.md).
There are no raw-array scans, diagnostic catalog copies, heap allocations or
price preparation on the query path. Construction builds the peel tree, its
chronological group hierarchy, destructive length tries and exception cascades.
The two directional cascades sort by bounded vertex labels. The constructor
discards temporary hull cells and incidence lists, as well as the candidate
tree. Right-active slope comparisons implement shortest, then earliest, even
at repeated augmented keys. A query uses a constant number of root searches
and bounded descents. The proved construction schedule is linear; this
version's query bound is logarithmic in n, not yet in window size k.

Run `make chronological-check` and `make chronological-sanitize`.
The literal oracle enumerates intervals from raw entries; an additional
baseline is the independently constructed archived packed implementation.
The small panel enumerates every ternary input through length six, all
subwindows, every distinct-slope intersection and intervening cell. The
larger cases test combs, flats, rational ties, type limits and thresholds
for batched correction. Both endpoints and the exact signed numerator must
match.

For a reproducible work and memory comparison run `make build/chrono-counts`
then `build/chrono-counts`. [The recorded table](../bench/chrono-counts.tsv)
has 175 rows: seven sizes, five families, five window lengths, 64 queries per
row. The program meters requested C++ heap bytes above each index's
construction baseline, including temporary allocations, excluding process
overhead, call stack and the supplied input. It rejects any heap allocation
by either query. No comparison depends on CPU clocks or elapsed time.

**Practical limit.** On 4,096 random items the new index retains 8,132,556
heap bytes and peaks at 8,957,024; the archived index retains 179,248 and
peaks at 314,160. The linear construction theorem is not a recommendation
to replace the smaller packed implementation. The uncompressed per-node
vectors in this reference implementation are expensive.
