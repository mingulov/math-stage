# Fixed real alphabets and a succinct range index

[Read the working draft](OMSS-alphabets-draft.pdf) · [LaTeX source](alphabets.tex) · [Jo and Köppl, v2 §5.2 and §7](https://arxiv.org/html/2607.18739v2)

For a fixed alphabet of at least two real values and positive maximum, the worst number of pairwise incompatible nonnegative prices is Θ(n^(d/(d+1))), where d is the rational rank of (1,x). Worst case over alphabets of size at most s: Θₛ(n^(s/(s+1))). Jo and Köppl already established the binary case. Full-line, singleton and nonpositive cases are stated separately.

For all-price range queries and a fixed known alphabet, the paper gives an encoding of the text and index together in n log₂ s + oₛ(n) bits, with Oₛ(n) temporary construction words and Oₛ(log(n+1)) query work. The exact-real and word-arithmetic assumptions are explicit. There is no growing-alphabet or finite-denominator claim here.

## Reproduce

From this directory, using Python 3 (standard library only) and pdfLaTeX with AMS, geometry and hyperref:

    python3 check.py
    python3 packed.py
    python3 build.py

The source compiles on its own. The PDF builder runs three times with shell escape disabled, fails on missing references or overfull boxes, and writes `build/OMSS-alphabets-draft.pdf`. The tracked PDF is a review copy. No network request or other manuscript is required.

- **Envelope and witnesses:** 298 words, 14,194 exact window/price comparisons of all three witnesses, 1,788 independent packing-number comparisons. Small all-interval cases include intersection points, cells and exterior prices on rational words and words over ℚ(√2). The lower constructions check 38 unique winners by independent streaming optimum multiplicity.
- **Bit layout:** 249 encodings, 20,046 window/price tests; all three decoded winners are checked against interval enumeration. The test stores base-s text and fixed-capacity endpoint, count, key and rank fields in a packed bit image and retains no original word or real prefix-sum table. It tests padding, two-sided partial blocks, duplicate keys and varying cutoff. Python bigint shifts, reference sorts and enumerations do not implement or benchmark the paper's unit-cost model.

This author-review draft is not a new deposit, and the counting and encoding theorems are not claimed to be formalized in Lean.
