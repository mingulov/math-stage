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

The [separate fixed-alphabet paper](../paper-alphabets/) concerns another question. The [earlier combined manuscript](https://github.com/mingulov/math-stage/blob/0f50badc8f56edc9b22ad32a33d7073f6da8921cec07d0682b9fd57f7b362648/research/offset-segments/paper-v2/OMSS-v2-draft.pdf) preserves the proposed counting/selection extension, weighted material and ancillary claims. They are not needed to use this draft.

The original Lean statements have explicit primitive contracts. They do not prove the new resource bounds. The [new native construction](../range/PEEL.md) builds the candidate tree and the full chronological query index; its measured allocation cost is substantially higher than the packed baseline. See the [executable controls](../v2/) for chronological and local searches and [formal project](../formal/) for verified statements.

## Build locally

Use Python 3, pdfLaTeX and BibTeX with the standard article class, AMS packages, geometry, graphicx, booktabs, xcolor, hyperref and plain.bst. From this directory run

```sh
python3 build.py
```

The script compiles in a temporary directory with shell escape disabled. It checks the final log and writes `build/OMSS-v2-draft.pdf`. It leaves the tracked PDF and the existing version 1 build unchanged. PDF metadata and fonts may vary across TeX installations.
