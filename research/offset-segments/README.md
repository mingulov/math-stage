# Linear-Space Range Maximum-Sum Segment Queries with Offsets

**Denis Mingulov** · Independent Researcher · [ORCID](https://orcid.org/0009-0006-7509-2685) · December 2026 research preprint, not peer-reviewed

[Read the paper](paper/offset.pdf) · [LaTeX and arXiv build](paper/) · [Prior-art audit](PRIOR-ART.md) · [Cite](CITATION.cff) · DOI [10.5281/zenodo.25244591](https://doi.org/10.5281/zenodo.25244591) (all versions; v1: [10.5281/zenodo.25244592](https://doi.org/10.5281/zenodo.25244592))

Given a static array x and a query ([l,r), α), choose a **nonempty** subinterval of [l,r) maximizing the sum of x[i]−α. Return its score and endpoints. Break ties by shortest length, then earliest start. Offsets and input values may be arbitrary reals. All indices are zero-based, with exclusive right endpoints.

| Problem | Build | Space | Worst-case query |
| --- | ---: | ---: | ---: |
| Fixed array, variable offset | O(n) | O(n) words | O(log(n+1)) |
| Arbitrary range and offset | O(n log(n+1)) | O(n) words | O(log(n+1)) |

These are mathematical bounds, assuming exact constant-time real arithmetic and logarithmic-bit integer words with RAM operations. Space includes construction workspace. There is **no claim of priority for the first row**: it follows from earlier constrained Minkowski sum machinery. The proposed advance is meeting the two range targets in [Jo and Köppl, §7](https://arxiv.org/abs/2607.18739v1) simultaneously. No priority claim or peer review is implied.

**Why the range matters.** For earnings `[4,4,−9,3,3]`, price zero selects `[0,2)` over the whole array. Restrict availability to `[2,5)` and the answer becomes `[3,5)`. Raise the per-period cost to 3 in that window and `[3,4)` wins at score zero by both tie rules. This is the [R-OMSS query](PRIOR-ART.md#the-question-and-the-model), unlike KOI 2025, where only the shift changes.

## How it works

The same price applies at every position. Connect adjacent entries exactly when a positive adjusted suffix on the left meets a positive adjusted prefix on the right. Every shortest optimum must be a whole component of this path: it can neither drop a nonpositive end nor add a positive neighbor. As the price rises, edges disappear and components only split. Two hull scans and a Cartesian tree suffice to build a catalog for one block.

Arbitrary query ranges need local catalogs at every scale. The interval length plus a short path down a balanced tree identifies an answer through a nested family at its crossing node. Sample the shallower origin of each pair when merging catalogs up the tree. Long origin paths are then rare. Unary counts and high parts make the sampled keys directly decodable, so following a query down the tree does not incur a fresh binary search at every level.

## What was checked

* **[Lean 4](formal/).** [`Search.RAM.range_index`](formal/FormalResearch/Discrete/OffsetRAM.lean) starts with raw entries. It proves the score and both tie breaks for every legal range, plus explicit bounds on construction work, retained and peak space, and worst-case query work. The [cost model](formal/RAM.md) specifies the exact-real, word-RAM and rank/select contracts. The bounds are on a charged schedule, not measurements of Lean or certificates for native code. [`all_offsets_index`](formal/FormalResearch/Discrete/OffsetIndex.lean) is the distinct fixed-block theorem.
* **[Range model](range/).** Exact Python implementation with packed bit streams, no stored real breakpoints after construction. A finite audit compared 909,840 answers, including endpoint ties, with independent enumeration and scans. Python's object sizes and timing do not measure theoretical RAM use.
* **[Native range index](range/NATIVE.md).** Header-only GNU C++17 for signed 32-bit entries and rational prices, with a packed word layout and no stored activation keys. Returns the exact scaled score and both endpoints. Includes a comparison against explicit catalogs: the packed index saves space on dense examples, not on all inputs. This implementation is not verified by Lean.
* **[Range crossover](bench/CROSSOVER.md).** Five C++ methods compared on the same ranges and scores, including independent Jo–Köppl v1 threshold trees with both a shared linear catalog builder and a Sakai-style deletion builder. The result is a workload-dependent time/space trade-off, not a practical claim that the packed index always beats Jo–Köppl.
* **[Experimental hybrid](range/HYBRID.md).** Use explicit catalogs only within a capped payload and a proved aggregate probe bound, otherwise use packed. Independent short/one-block shortcuts and root samples are benchmarked separately. Opt-in only; the established index and theorem are unchanged.
* **[KOI 2025 solvers](contest/).** Standalone [GNU C++17](contest/solve.cpp) and [Python 3](contest/solve.py) for whole-array scores. The judge shift is **X = −α**. The [editorial baseline](contest/editorial.cpp) is an independent implementation. All three matched the official 154 cases, 132,005,433 answers each, byte for byte. No online submission. [Raw measurements, limitations and commands](bench/).
* **[Source map](PRIOR-ART.md).** Published and extended versions, problem variants, earlier geometric implications, exact model, related techniques and limits of the search.

## Reproduce

From this result directory, on Linux x86-64 with GNU Make, g++ and Python 3 (tests run with 3.12):

~~~sh
make check                          # build solvers, small exact differential checks
make sanitize                       # C++ AddressSanitizer and UndefinedBehaviorSanitizer
python3 bench/report.py --check      # five archived run logs and 28 published rows
make contest-full range-full native-full range-baselines-full hybrid-full  # generated audits
python3 bench/crossover.py --replay --case 1048576 notched      # same range answers
python3 bench/hybrid.py --report mixed                          # guarded index trial medians
python3 bench/native.py --replay     # range benchmark answers, not historical timings
python3 paper/build.py               # requires TeX; produces PDF and self-contained sources
python3 artifact.py --archive        # checked ZIP of this result, two licenses and CI
~~~

For kernel replay, use the [separate pinned commands](formal/README.md). The [official-suite replay](bench/README.md) needs the public KOI test archive, not included. The generated tests require no external datasets or private services. Building the paper or installing Lean dependencies may need network access. The archive is created from an explicit [file list](artifact.py) in a full checkout; it does not enumerate Git history, other research or build directories. Unpack it and run `sha256sum -c SHA256SUMS` at its root before rerunning these commands.

## Authorship, disclosure and reuse

OpenAI's GPT-6.3 Astra (`gpt-6.3-astra`), used through ChatGPT agents, substantially assisted with research, proof discovery and criticism, related-work searches, Lean formalization, implementation, experiment design, execution, and preparation of the manuscript and artifact. This goes beyond editing. See the paper's methods statement. Machine checks and AI-assisted review neither substitute for human scientific review nor establish novelty. This preprint has not undergone formal peer review; the author takes full responsibility for the final text and claims.

Copyright © 2026 Denis Mingulov. Code, Lean proofs, build and test scripts: [Apache-2.0](../../LICENSE). Manuscript, notes and original experimental reports: [CC BY 4.0](../../LICENSE-CC-BY-4.0). External papers, contests, data, dependencies and styles retain their own terms. Cite the work and record the precise revision used. [Archival guidance and per-result metadata](metadata/).
