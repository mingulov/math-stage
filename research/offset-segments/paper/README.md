# Build and inspect the paper

[Preprint PDF](offset.pdf) · [body](body.tex) · [bibliography](references.bib) · [prior-art audit](../PRIOR-ART.md)

Two front ends share exactly the same abstract and technical body. The [LIPIcs wrapper](offset.tex) makes the typeset preprint, with the proceedings banner hidden. The [article wrapper](arxiv.tex) makes the ordinary TeX version. This is not a published LIPIcs paper, and no submission or acceptance is implied.

From the result directory with Python 3, pdfLaTeX, BibTeX, Latin Modern and standard LaTeX packages:

~~~sh
python3 paper/build.py
# build/offset.pdf, build/arxiv.pdf, build/arxiv-source.tar.gz
tar tzf build/arxiv-source.tar.gz
~~~

Tested with pdfTeX 1.40.26 (TeX Live 2025/dev, Debian), including the packages in TeX Live's recommended and extra LaTeX/font collections. A full TeX Live distribution is simplest. On Ubuntu include `texlive-plain-generic` for `soul.sty` as well as `texlive-latex-extra`, `texlive-fonts-recommended`, `texlive-fonts-extra`, `texlive-science` and `lmodern`. The script runs with shell escape disabled. It downloads the official [LIPIcs v2021.1.3 author kit](https://submission.dagstuhl.de/styles/download-tag/lipics/v2021.1.3/authors/zip) and [plainurl.bst](https://mirrors.ibiblio.org/CTAN/biblio/bibtex/contrib/urlbst/plainurl.bst), checks both hashes and reads only the needed files in a temporary directory. They are not vendored. To use verified local copies, add `--styles /path/to/kit.zip --bst /path/to/plainurl.bst`. If an upstream file changes, inspect it rather than bypassing the checksum.

The source archive contains **one arxiv.tex**: the abstract, body, and BibTeX-produced bibliography are embedded. The builder compiles the archived source in a second empty directory. Date and archive metadata are fixed; exact PDF bytes can still depend on TeX and font versions. Before any submission review every page, reference, disclosure, right, and target policy. The current archive is a reproducibility output, not evidence of human author sign-off.

For a **private** conference-layout check only, set the environment variable `CPM_CONTACT` to an approved email and run `python3 paper/build.py --review`. This produces only `build/review.pdf` with a separate title page and visible author contact. It does not change the preprint or its source archive. Do not commit this file or run that option in public CI. Recheck the [call](https://cpm2027.github.io/p/call_for_papers.html), author and AI rules, page counts, and the final text before considering submission. No script here initiates one.
