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
