#!/usr/bin/env python3
"""Build a public PDF, arXiv archive, or a separate private review PDF."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
from urllib.request import urlopen
import zipfile


HERE = Path(__file__).resolve().parent
BUILD = HERE.parent / "build"
DATE = 1797292800  # 2026-12-15 00:00:00 UTC
STYLE = ("https://submission.dagstuhl.de/styles/download-tag/lipics/v2021.1.3/authors/zip",
         "b9a4a6d6b44444cc4b9463c8d402e8f41b87e411a344b4af2508cd5bed6c19ef")
BST = ("https://mirrors.ibiblio.org/CTAN/biblio/bibtex/contrib/urlbst/plainurl.bst",
       "3fed7ca6a2db55121e4856952f5d89655500e47e8a35af18a88f63752812f183")


def fetch(pair, existing):
    url, digest = pair
    if existing is None:
        with urlopen(url, timeout=60) as response:
            data = response.read(8 * 1024 * 1024)
    else:
        data = existing.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected digest for {existing or url}. Inspect before use.")
    return data


def run(folder, args):
    env = dict(os.environ, TZ="UTC", FORCE_SOURCE_DATE="1", SOURCE_DATE_EPOCH=str(DATE))
    env.pop("CPM_CONTACT", None)
    p = subprocess.run(args, cwd=folder, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        # Keep the review build local: a TeX error can echo an email address.
        raise SystemExit(p.stdout[-3000:].decode(errors="replace"))


def compile_pdf(folder, name, bib):
    latex = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
             "-file-line-error", "-halt-on-error", name + ".tex"]
    if bib:
        run(folder, latex)
        run(folder, ["bibtex", name])
        if "Warning--" in (folder / (name + ".blg")).read_text(errors="replace"):
            raise SystemExit(f"Check {name} bibliography")
    # At least two passes, then rerun (bounded) until labels and pages settle.
    for passes in range(1, 5):
        run(folder, latex)
        log = (folder / (name + ".log")).read_text(errors="replace")
        if passes >= 2 and not re.search(r"Rerun to get|Label\(s\) may have changed", log):
            break
    warnings = re.findall(r"^.*(?:Overfull|undefined references|undefined citations|"
                          r"Rerun to get|Label\(s\) may have changed|multiply defined).*$",
                          log, re.M | re.I)
    if warnings:
        raise SystemExit("\n".join(warnings))
    pdf = (folder / (name + ".pdf")).read_bytes()
    (BUILD / (name + ".pdf")).write_bytes(pdf)
    print(re.search(r"Output written on .+?\(\d+ pages?", log)[0] + ")",
          hashlib.sha256(pdf).hexdigest())


def make_arxiv(folder, bbl):
    # A single file; no class files, auxiliary files, private contact, or PDF.
    tex = (HERE / "arxiv.tex").read_text(encoding="utf-8")
    for name in ("abstract", "body"):
        tex = tex.replace(r"\input{" + name + ".tex}",
                          (HERE / (name + ".tex")).read_text(encoding="utf-8"))
    tex = tex.replace(r"\bibliographystyle{plainurl}", "")
    tex = tex.replace(r"\bibliography{references}", bbl)
    data = tex.encode()
    if r"\begin{thebibliography}" not in tex or r"\input" in tex:
        raise SystemExit("Incomplete standalone source")
    archive = BUILD / "arxiv-source.tar.gz"
    with archive.open("wb") as target, gzip.GzipFile(
            filename="", fileobj=target, mode="wb", mtime=DATE) as stream:
        with tarfile.open(fileobj=stream, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            info = tarfile.TarInfo("arxiv.tex")
            info.size, info.mtime, info.mode = len(data), DATE, 0o644
            tar.addfile(info, io.BytesIO(data))
    with tarfile.open(archive, "r:gz") as tar:
        if tar.getnames() != ["arxiv.tex"]:
            raise SystemExit("Unexpected archive members")
        (folder / "arxiv.tex").write_bytes(tar.extractfile("arxiv.tex").read())
    compile_pdf(folder, "arxiv", False)
    print(archive.name, hashlib.sha256(archive.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--styles", type=Path, help="local LIPIcs style archive")
    parser.add_argument("--bst", type=Path, help="local plainurl.bst")
    parser.add_argument("--review", action="store_true", help="private build using CPM_CONTACT")
    args = parser.parse_args()
    email = os.getenv("CPM_CONTACT", "") if args.review else ""
    if args.review and not re.fullmatch(r"[a-zA-Z0-9._+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]+", email):
        raise SystemExit("Set CPM_CONTACT to the author's approved email address")
    BUILD.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        with zipfile.ZipFile(io.BytesIO(fetch(STYLE, args.styles))) as z:
            for name in ("lipics-v2021.cls", "cc-by.pdf", "orcid.pdf", "lipics-logo-bw.pdf"):
                (folder / name).write_bytes(z.read(name))
        (folder / "plainurl.bst").write_bytes(fetch(BST, args.bst))
        for filename in ("abstract.tex", "body.tex", "references.bib"):
            shutil.copyfile(HERE / filename, folder / filename)
        name = "review" if args.review else "offset"
        shutil.copyfile(HERE / "offset.tex", folder / (name + ".tex"))
        if args.review:
            contact = (r"\author{Denis Mingulov}{Independent Researcher}{"
                       + email.replace("_", r"\_")
                       + r"}{https://orcid.org/0009-0006-7509-2685}{}")
            (folder / "contact.tex").write_text(contact + "\n")
        compile_pdf(folder, name, True)
        if not args.review:
            with tempfile.TemporaryDirectory() as standalone:
                make_arxiv(Path(standalone), (folder / "offset.bbl").read_text())


if __name__ == "__main__":
    main()
