#!/usr/bin/env python3
"""Verify the explicit result allowlist and optionally write a source-only ZIP."""
# SPDX-License-Identifier: Apache-2.0
import argparse
import hashlib
from pathlib import Path
import zipfile


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
PREFIX = "research/offset-segments/"
FILES = """
.gitignore
CITATION.cff
Makefile
PRIOR-ART.md
README.md
artifact.py
bench/CROSSOVER.md
bench/README.md
bench/build-dominated.json
bench/crossover-spots.json
bench/crossover.cpp
bench/crossover.json
bench/crossover.py
bench/crossover_spots.py
bench/full.json
bench/hybrid.cpp
bench/hybrid.json
bench/hybrid.py
bench/generate.py
bench/native.cpp
bench/native.json
bench/native.py
bench/official-san.json
bench/official.json
bench/official.py
bench/range_baselines.hpp
bench/report.py
bench/run.py
bench/sanitized.json
contest/README.md
contest/editorial.cpp
contest/solve.cpp
contest/solve.py
formal/FormalResearch.lean
formal/FormalResearch/Audit.lean
formal/FormalResearch/Discrete/OffsetAccelerated.lean
formal/FormalResearch/Discrete/OffsetAccess.lean
formal/FormalResearch/Discrete/OffsetAnswer.lean
formal/FormalResearch/Discrete/OffsetArena.lean
formal/FormalResearch/Discrete/OffsetAssembly.lean
formal/FormalResearch/Discrete/OffsetBuckets.lean
formal/FormalResearch/Discrete/OffsetBuild.lean
formal/FormalResearch/Discrete/OffsetCapacity.lean
formal/FormalResearch/Discrete/OffsetCartesian.lean
formal/FormalResearch/Discrete/OffsetCascade.lean
formal/FormalResearch/Discrete/OffsetCompare.lean
formal/FormalResearch/Discrete/OffsetComponents.lean
formal/FormalResearch/Discrete/OffsetContract.lean
formal/FormalResearch/Discrete/OffsetCounts.lean
formal/FormalResearch/Discrete/OffsetCover.lean
formal/FormalResearch/Discrete/OffsetCrossings.lean
formal/FormalResearch/Discrete/OffsetDecode.lean
formal/FormalResearch/Discrete/OffsetDensity.lean
formal/FormalResearch/Discrete/OffsetDirect.lean
formal/FormalResearch/Discrete/OffsetDirectory.lean
formal/FormalResearch/Discrete/OffsetEnvelope.lean
formal/FormalResearch/Discrete/OffsetFinite.lean
formal/FormalResearch/Discrete/OffsetHome.lean
formal/FormalResearch/Discrete/OffsetHybridBudget.lean
formal/FormalResearch/Discrete/OffsetIndex.lean
formal/FormalResearch/Discrete/OffsetLengths.lean
formal/FormalResearch/Discrete/OffsetLines.lean
formal/FormalResearch/Discrete/OffsetLookup.lean
formal/FormalResearch/Discrete/OffsetMerge.lean
formal/FormalResearch/Discrete/OffsetOrigins.lean
formal/FormalResearch/Discrete/OffsetPacked.lean
formal/FormalResearch/Discrete/OffsetPayload.lean
formal/FormalResearch/Discrete/OffsetProbe.lean
formal/FormalResearch/Discrete/OffsetQuery.lean
formal/FormalResearch/Discrete/OffsetQueues.lean
formal/FormalResearch/Discrete/OffsetRAM.lean
formal/FormalResearch/Discrete/OffsetRange.lean
formal/FormalResearch/Discrete/OffsetRead.lean
formal/FormalResearch/Discrete/OffsetReader.lean
formal/FormalResearch/Discrete/OffsetRebuild.lean
formal/FormalResearch/Discrete/OffsetScatter.lean
formal/FormalResearch/Discrete/OffsetSchedule.lean
formal/FormalResearch/Discrete/OffsetSearch.lean
formal/FormalResearch/Discrete/OffsetSegment.lean
formal/FormalResearch/Discrete/OffsetSize.lean
formal/FormalResearch/Discrete/OffsetSlots.lean
formal/FormalResearch/Discrete/OffsetSources.lean
formal/FormalResearch/Discrete/OffsetStorage.lean
formal/FormalResearch/Discrete/OffsetStreams.lean
formal/FormalResearch/Discrete/OffsetStructure.lean
formal/FormalResearch/Discrete/OffsetSummary.lean
formal/FormalResearch/Discrete/OffsetTariffs.lean
formal/FormalResearch/Discrete/OffsetTraversal.lean
formal/FormalResearch/Discrete/OffsetWire.lean
formal/FormalResearch/Discrete/OffsetWordAddress.lean
formal/FormalResearch/Discrete/OffsetWordBits.lean
formal/FormalResearch/Discrete/OffsetWordFields.lean
formal/FormalResearch/Discrete/OffsetWordGroups.lean
formal/FormalResearch/Discrete/OffsetWordLayout.lean
formal/FormalResearch/Discrete/OffsetWordStreams.lean
formal/FormalResearch/Discrete/OffsetWordTape.lean
formal/RAM.md
formal/README.md
formal/lake-manifest.json
formal/lakefile.toml
formal/lean-toolchain
formal/scripts/AxiomCheck.lean
formal/scripts/check_imports.py
formal/scripts/check_pins.py
metadata/README.md
metadata/artifact.json
metadata/preprint.json
paper/README.md
paper/abstract.tex
paper/arxiv.tex
paper/body.tex
paper/build.py
paper/offset.pdf
paper/offset.tex
paper/references.bib
range/HYBRID.md
range/NATIVE.md
range/README.md
range/bits.py
range/compact.py
range/hybrid.hpp
range/index.hpp
range/packed_bits.hpp
tests/contest.py
tests/hybrid.cpp
tests/native.cpp
tests/range_baselines.cpp
tests/range_index.py
""".strip().splitlines()
SHARED = (".github/workflows/offset-segments.yml", "LICENSE", "LICENSE-CC-BY-4.0")


def contents():
    for name in sorted(list(SHARED) + [PREFIX + f for f in FILES]):
        path = PROJECT / name
        if not path.is_file() or path.resolve() != path:
            raise ValueError(f"Expected regular file {name}")
        yield name, path.read_bytes()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true", help="create build/offset-segments.zip")
    args = parser.parse_args()
    files = dict(contents())
    if len(files) != len(FILES) + len(SHARED):
        raise SystemExit("Duplicated archive entry")
    lines = [sha(blob) + "  " + name + "\n" for name, blob in files.items()]
    digest_file = "".join(lines).encode()
    print(f"{len(files)} source files; SHA256SUMS digest {sha(digest_file)}")
    if args.archive:
        dest = HERE / "build" / "offset-segments.zip"
        dest.parent.mkdir(exist_ok=True)
        files["SHA256SUMS"] = digest_file
        with zipfile.ZipFile(dest, "w", compression=zipfile.ZIP_STORED) as out:
            for name, blob in files.items():
                entry = zipfile.ZipInfo(name, date_time=(2026, 12, 15, 0, 0, 0))
                entry.create_system = 3
                entry.external_attr = 0o100644 << 16
                out.writestr(entry, blob)
        with zipfile.ZipFile(dest) as z:
            if z.namelist() != list(files) or any(z.read(k) != v for k, v in files.items()):
                raise SystemExit("Failed archive readback")
        print(sha(dest.read_bytes()), dest.name)


if __name__ == "__main__":
    main()
