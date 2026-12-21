# Exact range-index model

For the [native C++17 implementation and memory measurements](NATIVE.md), use `index.hpp`. This page describes the separate Python model of the paper’s layout.

This is an independent, executable model of the compressed range index. [compact.py](compact.py) builds local Cartesian catalogs, merges the five sources in stable order, promotes the shallower of each pair, and discards the original real breakpoint lists after use. The final index keeps cumulative sums and **no explicit cascade keys or per-entry origin pointers**. [bits.py](bits.py) implements the variable-width streams, select delimiters, and the short-block rank/select scheme. The word layout is modeled, not hardware-optimized. Python heap overhead, bignums, reference counting, recursive calls and Fraction arithmetic do not measure the claimed RAM costs.

```sh
# From the result directory
PYTHONPATH=range python3 - <<'PY'
from compact import RangeIndex
from fractions import Fraction
idx = RangeIndex([4, -3, 1])
print(idx.query(0, 3, 0))                  # (4, 0, 1)
print(idx.query(1, 3, Fraction(1, 2)))     # (Fraction(1, 2), 2, 3)
PY
python3 tests/range_index.py
python3 tests/range_index.py --depth 7 --max-power 11 --sampled 100
```

All intervals are zero-based, half-open, and nonempty. Use Python integers or exact `Fraction` objects. Positive prices **subtract**. Return format: adjusted score, start, exclusive end. The shortest maximizer is selected, then the earliest.

## Direct origin lookup

Let v span m leaves. In augmented list A(v), suppose entry p originates d levels down at w, where it has slot j in A(w). All positions are zero-based. The 4d-bit field encodes the downward path and:

* d = 0: the slot is p itself.
* 2d > log₂ m: store j directly in 3d bits. The size of A(w) is at most 6m/2ᵈ, less than or equal to 3·2ᵈ here.
* Otherwise, store the 2d-bit rank of p among entries of w in its block of 4ᵈ positions in A(v), and the low d bits of j. Store unary counts per block for w, and unary increments of ⌊j/2ᵈ⌋ in occurrence order. Two selects recover the full j. The address of the directory for w is 2ᵈ plus its path value.

The tail bound ∑ over p of d(p) ≤ 6m pays for the fields and delimiters. At depth d the number of per-origin blocks is O(2ᵈ + m/2ᵈ). The high-part streams use O(m/2ᵈ) bits at that depth, since the total list length of all possible owners there is at most 6m and the sampled-item count is at most 6m/2ᵈ. Directory pointers need O(√m) words per node, summing to O(n) words. See the [proof](../paper/offset.pdf) for local interval decoding, equal-price handling, and construction.

## Checks

The full command checked 168 bitvectors, 3,356 indexes, 88,892 range instances, and 909,840 exact queries. For **every** ternary array through length 7 and every subrange, [the oracle](../tests/range_index.py) constructs every literal interval line. It tests every pairwise intersection of distinct slopes, midpoints of adjacent cells, and both exterior cells. These tests are exhaustive in that finite family only. Larger cases use independent linear scans: constant, monotone, near-tied, rational, very large integer, and non-power-of-two inputs, with seed 20261215. Audit mode cross-checked 753,441 local intervals, 1,308,700 augmented keys (including 450,981 shallow and 104,278 deep referrals), 3,440,500 bridge tests and 213,662 depth bounds against the transient lists. Repeated prices and repeated bridge checks are counted, not deduplicated.

The [Lean development](../formal/) independently proves correctness for a finite tree of bit vectors and prefix sums. Its stable merge at equal prices can differ from this model’s heap order, but both pass a tied group as a whole. The proof does not verify the Python code, physical word layout or constant-time rank/select.
