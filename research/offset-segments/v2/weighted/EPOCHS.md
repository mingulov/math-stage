# Why a weighted prefix needs a boundary correction

[Manuscript, Appendix B.2](../../paper-v2/OMSS-v2-draft.pdf) · [Independent exact check](../controls/epoch_gate.py) · [C++ implementation](epochs_index.hpp)

Consider three unit-duration items with masses 1, 2 and 3. Give each its own group. At price zero the full sequence has one increasing sequence of prefix sums, so its only complete peak selects all three items. Now stop after the second item. The correct answer is [0,2) with score 3. The best individual group scores 2. A catalog of complete peaks over **all** prices still misses [0,2). Below price 1 the third item strictly improves it. From price 1 onward the first item can be dropped, with the shorter interval winning equality.

This note proves the reduction used inside a weighted range index. It covers the candidate set, its generation and one boundary correction. The packed search structure and its end-to-end resource bounds require additional arguments.

## Definitions

Take $s$ items of positive durations and arbitrary real masses. Let $X_i,Y_i$ denote total duration and mass before position $i$, and put $F_i=Y_i-αX_i$ at a real price $α$. An interval $[a,b)$ has score $F_b-F_a$. Maximize over nonempty intervals, breaking ties by shorter duration, then earlier start.

Start a new block of prefix vertices at zero and at each $j>0$ with $F_j$ at most every earlier value. Such a block is called an epoch. For each epoch $[a,c)$ choose the earliest vertex $b$ with largest $F_b$ in the epoch. Save the **complete peak** $[a,b)$ if $b>a$. Here $c$ may equal $s+1$.

A vertex $j$ starts an epoch precisely when

$$
α ≥ λ_j = \max_{0≤i<j} \frac{Y_j-Y_i}{X_j-X_i}.
$$

Thus epochs only split as the price rises. At any vertex strictly inside an epoch, the best interval ending there starts at the latest minimum, namely $a$. At a new minimum every interval ending there has nonpositive score.

## Why the family stays small

Peaks across prices are disjoint or nested. Compare an earlier epoch with a later epoch inside it. If the later epoch excludes the old peak vertex, it lies entirely on one side of that vertex. If it contains the vertex, every vertex farther right loses value strictly faster as the price increases. The new peak therefore cannot move right past the old one. This proves the assertion, including simultaneous splits. A laminar family of distinct nonempty intervals on $s$ items has size at most $2s-1$. Add all missing singletons and the full interval. In the resulting containment tree each internal node has at least two children.

### Generating the peaks without sorting real thresholds

Maintain the lower hull of $(X_i,Y_i)$ in increasing index order. Before inserting $j$, remove the last point $q$ while its predecessor $p$ satisfies $slope(p,q) ≥ slope(q,j)$. A removed point lies on or above the new chord, so its slope to any future vertex cannot exceed both endpoint slopes. The remaining consecutive slopes increase, and the final one to $j$ is maximal by weighted averaging. Record it as $λ_j$. Each vertex enters once and leaves at most once.

Use a min-Cartesian tree on the thresholds with ties in index order. Its leaves are the prefix vertices. An internal vertex $j$ separates the leaves just before $j$. Its epoch exists from the parent threshold $B$ up to its own threshold $D$, including $B$ and excluding $D$. Use negative infinity at the root for $B$ and positive infinity at leaves for $D$. Equal thresholds give empty periods. The monotone stack constructs this tree in linear time.

Build upper envelopes of the vertex lines bottom up. A leaf returns its one line. Each child returns the portion needed below $D$. Join the right chain followed by the left chain, in decreasing vertex order. Delete a middle line at the join whenever its activation is at least the next activation. A line with no open interval of victory is redundant because the earlier vertex wins at equality. Repeat until activations strictly increase. Only the join can create a violation. This yields the correct envelope below $D$ because both child envelopes were exact there.

Read the last line $b$ with activation $A$ (negative infinity if alone), initially using $E=D$. Emit $[a,b)$ if $b>a$ and $\max(A,B)<E$. If $A<B$ or this is the only line, stop. Otherwise remove the line, set $E=\min(E,A)$ and repeat. This leaves an exact envelope below $B$ for the parent. At equality $A=B$ the removed line wins at the boundary, while its predecessor must not be emitted for that equality alone. Every deletion is permanent and every node has at most one final read without deletion. With linked chains and constant-time exact comparisons the work and temporary space are linear, even for an unbalanced tree.

## Reduction for every prefix of whole groups

Partition the items into consecutive nonempty groups. Associate with each group its internal optimum as a function of price and all complete peaks that start in a previous group and end with an item in this group. Keep a peak eligible at every price. It always describes a legal interval.

For a prefix ending at group boundary $k$, take the best candidate in the included groups and compare it with at most one more interval.

1. Find the canonical nonempty suffix of $[0,k)$. Its start $a$ is the **last** minimum among $F_0,…,F_{k-1}$. In particular the empty suffix is excluded.
2. Let $t$ be the exclusive end of the group containing item $a$. If $t<k$, take the canonical nonempty prefix of $[t,k)$ ending at $b$ and offer $[a,b)$.

**Proof.** If the best score is nonpositive, all individual scores are nonpositive. A shortest winner consists of one item and is covered within a group. Otherwise the winning end is strictly inside an epoch and its start is the first vertex of that epoch. If the full peak ends by $k$, it is at least as good as the winner and at least as short on equality. Consequently the winner is already covered by an internal candidate or a crossing peak.

If the full peak ends after $k$, the epoch includes $k$. The suffix in step 1 therefore recovers its start. An optimum confined to one group is already covered. A crossing optimum ends strictly beyond $t$. All such intervals with this start share the summand $F_t-F_a$, so step 2 chooses their best end, including the duration tie. Every offered interval is feasible. For suffixes of groups reverse the word and retain the original coordinate priority when scores and durations tie.

In the opening example the suffix starts at zero and the next group ends at two. The correction recovers the missing score 3. For an expanded RLE window also apply the separate clipped-run and singleton rules from Appendix B.2.

## Independent finite check

From the offset-segments directory run `python3 -B v2/controls/epoch_gate.py` with assertions enabled. It constructs peaks by exhaustive price traversal, independently of the Cartesian tree. It enumerates weights 1 and 2, masses −1 through 1, every group partition and both endpoint priorities through four items, then 112 seeded larger cases. It compares all prefix answers against all feasible intervals. It also checks group admission at the moment each group joins its predecessors. The split price of an epoch and the admission of a candidate are different events.

| Observation | Count |
|---|---:|
| Instances | 22,732 |
| Prices across instances | 512,764 |
| Prefix comparisons | 1,325,993 |
| Answers changed by the correction | 67,528 |
| Finite admission events | 103,024 |
| Events where substituting the final group cutoff fails the equality check | 19,369 |

These are constructed test cases. The counts do not estimate how often a correction is needed in an application.
