#!/usr/bin/env python3
"""Build the stand-alone paper with no shell escape or external TeX inputs."""
# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    shutil.copyfile(root/'alphabets.tex', work/'alphabets.tex')
    for _ in range(3):
        p = subprocess.run(['pdflatex', '-no-shell-escape', '-interaction=nonstopmode',
                            '-halt-on-error', 'alphabets.tex'], cwd=work, text=True,
                           errors='replace', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            raise SystemExit(p.stdout)
    log = (work/'alphabets.log').read_text(errors='replace')
    bad = [line for line in log.splitlines() if re.search(
        r'undefined|multiply defined|Overfull|Rerun to get|Missing character:', line)]
    if bad:
        raise SystemExit('\n'.join(bad))
    target = root/'build'/'OMSS-alphabets-draft.pdf'
    target.parent.mkdir(exist_ok=True)
    shutil.copyfile(work/'alphabets.pdf', target)
    print(target.name)
