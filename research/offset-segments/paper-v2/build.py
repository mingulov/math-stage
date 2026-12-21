#!/usr/bin/env python3
"""Build the working manuscript in isolation using local TeX packages."""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for pattern in ("*.tex", "*.bib"):
            for src in ROOT.glob(pattern):
                shutil.copyfile(src, work / src.name)
        latex = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "offset.tex"]
        for cmd in (latex, ["bibtex", "offset"], latex, latex):
            result = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, errors="replace")
            if result.returncode or (cmd[0] == "bibtex" and "Warning--" in result.stdout):
                raise SystemExit(result.stdout)
        log = (work / "offset.log").read_text(errors="replace")
        bad = [line for line in log.splitlines() if re.search(
            r"undefined|multiply defined|Overfull|Rerun to get|Missing character:", line)]
        if bad:
            raise SystemExit("\n".join(bad))
        target = ROOT / "build" / "OMSS-v2-draft.pdf"
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(work / "offset.pdf", target)
        print(target)


if __name__ == "__main__":
    main()
