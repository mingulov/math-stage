from pathlib import Path
import re
root = Path("FormalResearch.lean").read_text()
imports = set(re.findall(r"^import\s+([\w.]+)\s*$", root, re.M))
required = {".".join(p.with_suffix("").parts)
            for p in Path("FormalResearch").rglob("*.lean")
            if p != Path("FormalResearch/Audit.lean")}
missing = required - imports
if missing:
    raise SystemExit("Missing root imports: " + ", ".join(sorted(missing)))
print("All proof modules imported.")
