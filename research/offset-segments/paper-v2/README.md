# Range maximum-sum segment queries with offsets · working revision

[Read the draft](OMSS-v2-draft.pdf) · [LaTeX entry point](offset.tex) · [Archived preprint](https://doi.org/10.5281/zenodo.25244592) · [Version 1 source](https://github.com/mingulov/math/tree/offset-segments-v1/research/offset-segments/paper)

This directory is a proposed revision for author review. The version 1 DOI, tag and accompanying formal proofs identify the earlier work. No new release or peer review is implied.

## What to review

For a nonempty window of k items in a static array of length n, the query returns a maximum adjusted sum, preferring the shortest interval and then its earliest start. The ordinary problem has unit durations. All rows assume the exact-arithmetic model stated in the paper.

| Construction | Preprocessing | Space including workspace | Worst-case query |
| --- | --- | --- | --- |
| Archived packed index | O(n log(n+1)) | O(n) words | O(log(n+1)) |
| Chronological merge tree, Sections 6–7 | O(n) | O(n) words | O(log(n+1)) |
| Window-sensitive index, Section 8 | O(n) | O(n) words | O(log(k+1)) |

Section 9 studies finite alphabets. Appendix A considers tied answers. Appendix B treats weighted durations and the arithmetic model. Appendix C surveys additional proposals whose full proofs are outside this manuscript.
Section 9.1 gives a fixed real alphabet encoding including the input and accounts separately for construction memory. Appendix B.2 compares run-aligned and clipped windows with Jo and Köppl, version 2 of 15 December 2026. The faster window construction and binary run-count space bound still require full proof review.

The original Lean statements have explicit primitive contracts. They do not cover the new constructions. Section 10 separates the older experiments from later finite tests. The linear construction, local search accounting, tie-handling rules and arithmetic simulation need independent review.

## Build locally

Use Python 3, pdfLaTeX and BibTeX with the standard article class, AMS packages, geometry, graphicx, booktabs, xcolor, hyperref and plain.bst. From this directory run

```sh
python3 build.py
```

The script compiles in a temporary directory with shell escape disabled. It checks the final log and writes `build/OMSS-v2-draft.pdf`. It leaves the tracked PDF and the existing version 1 build unchanged. PDF metadata and fonts may vary across TeX installations.
