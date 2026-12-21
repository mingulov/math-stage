# Citation and archival preparation

The [result citation](../CITATION.cff) names a preprint, not a conference paper. Include the exact public commit in citations to the code. No arXiv identifier has been assigned, and these scripts assign none.

## Published record

Version `offset-segments-v1` was published on Zenodo on 15 December 2026 as [record 25244592](https://zenodo.org/records/25244592). Version DOI [10.5281/zenodo.25244592](https://doi.org/10.5281/zenodo.25244592) identifies exactly these files; concept DOI [10.5281/zenodo.25244591](https://doi.org/10.5281/zenodo.25244591) resolves to the latest version. The files were built from tag [`offset-segments-v1`](https://github.com/mingulov/math/tree/offset-segments-v1). Zenodo lists the MD5 values; it does not store the SHA-256 values.

| File | Bytes | MD5 | SHA-256 |
| --- | ---: | --- | --- |
| `offset.pdf` | 566,471 | `45758bc68eb3ce2e26dfdf7765e51fab` | `f3b0ef9379a292c1332024160fa54dfb257b42d6e72c723aac31c324f4f59dab` |
| `arxiv-source.tar.gz` | 21,012 | `532a01450d2eaece4131180145296e4f` | `7ef0a6624acba30ec6b5e8d6395ce21059d7c6c82cce6ef709ed9081bb653d07` |
| `offset-segments.zip` | 1,831,041 | `f843226d5474bb1239f39d17f8a75876` | `77bf1f4b996161977054ea944934e0daf234ffc1864e3d9159676a8f61d31aba` |

The `SHA256SUMS` file at the root of the ZIP has SHA-256 `631e45e9469e9a62961a680b46ae53c077224c8f5b3fc3c17cfe6799ce5d8ebb`. For a later version, use Zenodo's **New version** on this record, so the concept DOI stays the same.

## Preparing a deposit

The repository hosts multiple results. Do **not** make this result's metadata the repository-wide release metadata.

Deposit this result as **one Zenodo record holding all files together**, so the code-and-logs snapshot stays fixed under the same DOI as the manuscript and does not depend on future GitHub commits:

* Files in the single record: the preprint PDF (`paper/offset.pdf`, refreshed from the [paper build](../paper/README.md)), the self-contained TeX source archive (`build/arxiv-source.tar.gz` from that build), and the reproducibility archive `offset-segments.zip` from `python3 artifact.py --archive` — code, Lean proofs, tests and run logs, with `SHA256SUMS` at its root — attached as an additional file in the same record. Use this result-only archive, not a repository export. It excludes third-party tests, style files, dependency caches, private contact and build outputs other than the published PDF.
* Licenses: list both licenses on the single record, each with its scope — CC BY 4.0 for the manuscript and original reports, Apache-2.0 for code, Lean proofs and build/test scripts — following [Zenodo's mixed-license guidance](https://help.zenodo.org/docs/deposit/describe-records/licenses/). [preprint.json](preprint.json) holds the manuscript fields (title, creators, description, keywords, and related identifiers for other cited works); [artifact.json](artifact.json) holds the complementary software fields (license scopes and the artifact description). Merge both worksheets into the one record's fields instead of creating two records. If a separate manuscript record already exists, add the archive to that record, or link the records with **Is supplement to** and real persistent identifiers on both sides. Cite an existing DOI rather than minting a duplicate for the same object.
* The GitHub links in [body.tex](../paper/body.tex) point at the release tag `offset-segments-v1`, not a moving branch, and the title page carries the reserved DOI. Create that tag on the merged commit and push it before publishing the record, so the links resolve. A later version needs a new tag and Zenodo's new version DOI.
* After a public revision is selected, record its immutable URL and checksums — the PDF and TeX archive hashes from the paper build and the `SHA256SUMS` digest printed by `artifact.py` — choose the actual version and publication date, and recheck all metadata and licenses. Before depositing, verify that the repository is public and that every path and Lean identifier named in the paper (for example `bench/CROSSOVER.md`, `range/HYBRID.md`, `Search.Wire.range_index`, `Search.RAM.range_with_builder`) resolves in that revision. Check the author and disclosure statements first.

No script creates a release, contacts Zenodo, assigns a DOI, or submits anything. Dates, version and cross-record identifiers that depend on a future release are intentionally not invented.
