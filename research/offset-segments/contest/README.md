# Sequence and Queries (수열과 쿼리): whole-array scores

[KOI 2025, second round, problem statement](https://assets.koi.or.kr/koi/2025/2/problems/seqquery.pdf) · [Koo's official solution](https://assets.koi.or.kr/koi/2025/2/solutions/seqquery.pdf) · [QOJ 16599](https://qoj.ac/problem/16599) · [BOJ 34208](https://www.acmicpc.net/problem/34208).

BOJ lists it as *수열과 쿼리 46* (its series number), high school problem 3 and middle school problem 4; the solver headers keep that name because the archived benchmark logs pin their hashes.

**Use [solve.cpp](solve.cpp) (GNU C++17) for a tight time limit.** [solve.py](solve.py) is a standalone Python 3.8+ alternative. No packages or files besides the one selected are needed. Neither program has been submitted to a judge. The QOJ page listed 3 s / 1024 MB, BOJ 3 s / 2048 MB when checked on 14 December 2026. Language adjustments and hardware may differ. See [measurements](../bench/README.md).

## Contract and example

Read `N Q`, then N array values and Q **additive** shifts X, all whitespace-separated integers. Both counts are in [1, 1,000,000]; values and shifts have absolute value at most 1,000,000,000. For each X, on its own line print the maximum sum of a **nonempty** contiguous interval after adding X to each element. Queries are independent. In the [paper](../paper/offset.pdf), **α = −X**. No range endpoints are in the input.

```sh
# From the result directory
make
printf '3 4\n4 -3 1\n-6 0 1 2\n' | build/solve
printf '3 4\n4 -3 1\n-6 0 1 2\n' | python3 contest/solve.py
# Both print -2, 4, 5, 8 on separate lines.
```

## From the interval certificate to scores

A shortest maximizing interval cannot lose either side of an internal cut without decreasing the score. Both sides therefore have strictly positive adjusted sum. Nor can an adjacent segment be profitably added. Consequently this interval is a whole component of the path with each cut open precisely when a positive suffix and positive prefix meet there. The implication is one-way. At X = 0 on [4, −3, 1], the component [−3, 1] loses to [4].

In C++, a cut's threshold is the smaller of the two maximum means. A stack of adjacent blocks with strictly increasing means gives the greatest suffix mean at its last block; merging on a nonincrease is the ordinary lower-hull operation on cumulative points. Reverse the array for prefixes. The output path components, over *all* thresholds, are nodes in the cut-minimum Cartesian tree. During a right-to-left scan a cut popped at j has boundaries j and the new stack top. Each cut is pushed and popped once, and ties favor the left cut. Singletons are considered separately.

For Python, **integer** X permits a simpler exact predicate. A block of sum s and length k is positive iff X exceeds its price ⌊−s/k⌋. Maintain strictly decreasing prices, combining the last two blocks A,B when price(A) ≤ price(B). This can remove the possible start between A and B. For any future suffix beginning there, write its sum as B+C (C possibly empty), with scores evaluated at the chosen X. If B is positive, A is positive too, and A+B+C is better. If B is nonpositive, removing B gives C at least as good; when C is empty, the removed suffix was not positive. Thus no merge destroys *existence* of a positive suffix at any current or future endpoint. This argument can be applied to each discarded start in chronological order. Among remaining blocks, such a suffix exists precisely when the last block is positive, since otherwise all blocks are nonpositive. This proves the stored threshold for all integer X simultaneously, including the floor ties. The larger of the two directional prices must be exceeded, so the stack for cut prices is a **maximum** Cartesian stack. The right pass reuses storage from the left pass after its last read. This optimization does not apply to arbitrary real queries.

Within each candidate length keep only the best raw sum. Some lengths can be absent, and a retained sum need not be best among all original intervals of its length. Scan occupied lengths in increasing order. When adding a longer line with sum b to a shorter one with sum a and length gap g, the first integer X where it strictly wins is ⌊(a−b)/g⌋+1. If this is no later than the previous line's start, pop the latter. At equal scores a shorter interval suffices. For C++ truncating division the expression is `diff/g + (diff%g >= 0)`, also for negative exact multiples. The first entry has a sentinel below all real activations encountered on this bounded input.

Before binary search, partition the bounded shift domain into power-of-two-width bins. Store the first activation ≥ each bin boundary by a linear scan. Search the half-open slice for X's bin for the first activation > X, then step back **in the full array**, even if the slice was empty. There are O(h+1) bins for h lines. This affects constants, not the O(log(N+1)) worst case. Construction takes O(N) word operations. Working storage is O(N) excluding I/O, and Python's line-based input buffer can also hold O(Q) tokens.

## Baseline and bounds

[editorial.cpp](editorial.cpp) is an independent implementation of the official solution, pp. 1–2, subtasks 6–7. Recursively split the ordered **prefix indices** at m. For i ≤ m < j the pair (j−i, P[j]−P[i]) is the sum of (m−i, −P[i]) and (j−m, P[j]). For any shift the support point of that sum is a sum of support points. Build both upper chains left to right, then merge their descending edge slopes (advance both on equality). This includes every exposed vertex; simultaneous moves discard at most collinear nonvertices. Updating global length buckets at every split covers every pair's split. Preprocessing takes O(N log(N+1)) time and O(N) words. Its I/O and coarse directory match the linear C++ version, but it does not use a cut certificate. [QOJ submission 3127645](https://qoj.ac/submission/3127645) led to sign-in; it was neither used nor timed. No third-party submission is redistributed.

A prefix or raw interval sum has magnitude at most 10¹⁵. A score or a difference of two raw sums is bounded by 2·10¹⁵, a transition by 2·10¹⁵+1, an index or length by 10⁶. C++ compares products in signed `__int128` **before** multiplication (a conservative bound is 2·10²¹ per product); scores and activations use signed 64 bits. The C++ density sentinel −1,000,000,001 and Python price sentinel 1,000,000,001 are strictly outside the input means or prices. Python integer operations are exact. These bounds are specific to the stated limits.
