#!/usr/bin/env python3
"""Verify the complete source distribution, module lists, and index coverage."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "SingularPerturbation.Framework"
GROUPS = {
    "OneDim": "Core ParabolicEngine ParabolicExistence CriticalNeumannEngine DriftDirichlet DriftTransmission TransmissionWeakComparison DriftCornerDirichlet BoundaryLayerTools PartitionWall PiecewiseComparison PiecewiseOuterSegments GeneralTransmission CompositeJetDifference",
    "TwoDim": "Core Comparison Coordinates ExistenceContract StripFourierSeries StripCompositeAsymptotics StripPolyAsymptotics AdvectiveStripSeries AsymmetricStripLayers AnnulusFourierSeries AnnulusAsymmetricLayers NonlinearComparison WeightedFourierAlgebra NonlinearAsymmetricLayers AnnulusNonlinearEngine AnnulusNonlinearLayers",
    "SpectralControl": "Core SpectralStability BoundaryControl GradientEnergyL1",
    "Router": "Catalog Router1D Router2D M8aExtension M8bExtension",
    "Quasilinear": "Core Interface RobinPeriodicExistence",
    "CoupledRoots": "Core ScalarCornerDirichlet CoupledSystems MultipleRootsExchange",
}
PRODUCTION = {f"{PREFIX}.{group}.{name}" for group, names in GROUPS.items() for name in names.split()}
LIBRARY = PRODUCTION | {PREFIX}
LIBRARY_FILES = {m.replace(".", "/") + ".lean": m for m in LIBRARY}
EXAMPLE = "examples/FrameworkRouting.lean"
CHECK = "checks/FrameworkAxioms.lean"
REGRESSIONS = {"examples/DriftTransmission.lean", "examples/DriftCornerAsymptotics.lean", "examples/AdvectiveStripAsymptotics.lean", "examples/AnnulusAsymptotics.lean", "examples/NonlinearStripAsymptotics.lean", "examples/NonlinearAnnulusAsymptotics.lean"}
TOPICS = {"one-dimensional", "two-dimensional", "spectral-control", "routing", "quasilinear", "coupled-roots"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LAYER_MODULE = f"{PREFIX}.OneDim.BoundaryLayerTools"
LAYER_ENTRIES = {f"M7a1D.Asymptotics.two_region_interior_layer_asymptotic_error{suffix}"
                 for suffix in ("", "_on_Ioc")}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def walk(directory, checkout, files):
    for path in directory.iterdir():
        name = path.name
        rel = path.relative_to(ROOT).as_posix()
        need(not path.is_symlink(), f"symbolic link: {rel}")
        if directory == ROOT and name == ".git" and checkout and path.is_dir():
            continue
        need(name not in {".git", ".lake", "__pycache__", ".DS_Store", ".pytest_cache", ".mypy_cache", "Thumbs.db"}
             and path.suffix not in {".pyc", ".pyo", ".log", ".olean", ".ilean", ".trace"},
             f"cache, log, or VCS metadata: {rel}")
        if path.is_dir():
            before = len(files)
            walk(path, checkout, files)
            need(len(files) > before, f"unregistered empty directory: {rel}")
        else:
            need(path.is_file(), f"not a regular file: {rel}")
            files.add(rel)


def table(path, columns):
    with (ROOT / path).open(encoding="utf-8", newline="") as handle:
        reader = csv.reader(handle, delimiter="\t", strict=True)
        need(next(reader, []) == columns.split(), f"invalid columns in {path}")
        for line, row in enumerate(reader, 2):
            need(len(row) == len(columns.split()), f"invalid row at {path}:{line}")
            yield row


def library_imports(module, path):
    text = (ROOT / path).read_text(encoding="utf-8")
    need(not re.search(r"(?m)^\s*#print\s+axioms\b", text), f"axiom diagnostic in library: {path}")
    imports = []
    for line in text.splitlines():
        if not re.match(r"^\s*(?:(?:public|private|meta)\s+)*import(?:\s|$)", line):
            continue
        m = re.fullmatch(r"import ([A-Za-z0-9_.]+)", line)
        need(m and m[1] in PRODUCTION | {"Mathlib"}, f"unexpected import in {path}: {line}")
        need(m[1] != module and m[1] not in imports, f"duplicate or self-import in {path}: {line}")
        imports.append(m[1])
    need(imports and (module != PREFIX or set(imports) == PRODUCTION), f"invalid import coverage: {path}")
    return imports


def check(checkout):
    files = set()
    walk(ROOT, checkout, files)
    need("SHA256SUMS" in files, "missing SHA256SUMS")
    listed = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9._/-]+)", line)
        need(m is not None, f"malformed checksum row: {line!r}")
        digest, rel = m.groups()
        need(rel in files - {"SHA256SUMS"} and rel not in listed, f"invalid checksum path: {rel}")
        need(sha(ROOT / rel) == digest, f"checksum mismatch: {rel}")
        listed.add(rel)
    need(listed == files - {"SHA256SUMS"}, f"unregistered files: {sorted(files - listed - {'SHA256SUMS'})}")
    need({p for p in files if p.endswith(".lean")} == LIBRARY_FILES.keys() | REGRESSIONS | {EXAMPLE, CHECK},
         f"expected {len(PRODUCTION)} production modules, the aggregate, all examples and the audit")
    for file, module in LIBRARY_FILES.items():
        library_imports(module, file)
    seen_sources = set()
    for module, path, digest in table("SOURCES.tsv", "module path sha256"):
        need(module not in seen_sources and LIBRARY_FILES.get(path) == module, f"invalid source row: {path}")
        need(sha(ROOT / path) == digest, f"invalid source checksum: {path}")
        seen_sources.add(module)
    need(seen_sources == LIBRARY, "incomplete source table")
    counts = dict.fromkeys(PRODUCTION, 0)
    names = set()
    layer_lines = (ROOT / (LAYER_MODULE.replace(".", "/") + ".lean")).read_text(encoding="utf-8").splitlines()
    line_caps = {m: len((ROOT / p).read_text(encoding="utf-8").splitlines()) for p, m in LIBRARY_FILES.items()}
    for module, name, kind, line, axioms in table("DECLARATIONS.tsv", "module declaration kind line transitive_axioms"):
        need(module in counts and "." in name and name not in names, f"invalid declaration row: {name}")
        need(kind in {"def", "theorem", "opaque", "quot", "inductive", "constructor", "recursor"},
             f"unknown declaration kind: {name}: {kind}")
        need(line.isdecimal() and 0 <= int(line) <= line_caps[module], f"invalid source line: {name}")
        need(not axioms or set(axioms.split(",")) <= AXIOMS, f"invalid axiom field: {name}")
        if name in LAYER_ENTRIES:
            short_name = name.rsplit(".", 1)[1]
            need(module == LAYER_MODULE and kind == "theorem" and int(line) > 0
                 and layer_lines[int(line) - 1].startswith(f"theorem {short_name} "),
                 f"invalid interior-layer theorem source location: {name}")
        names.add(name)
        counts[module] += 1
    need(LAYER_ENTRIES <= names, "missing interior-layer theorem entries")
    seen = set()
    topics = set()
    for topic, module, path, count, example, summary, keys in table(
        "docs/Modules.tsv", "topic module path public_declarations example summary keywords"
    ):
        need(module not in seen and module in PRODUCTION and LIBRARY_FILES.get(path) == module,
             f"invalid module row: {module}")
        need(count.isdecimal() and int(count) == counts[module] > 0, f"incorrect index count: {module}")
        need(topic in TOPICS and example in REGRESSIONS | {EXAMPLE} and summary.strip() and keys.strip(),
             f"incomplete module metadata: {module}")
        seen.add(module)
        topics.add(topic)
    need(seen == PRODUCTION and topics == TOPICS, "incomplete module metadata")
    release = json.loads((ROOT / "RELEASE.json").read_text(encoding="utf-8"))
    need(release["library_modules"] == len(LIBRARY) and release["production_modules"] == len(PRODUCTION)
         and release["indexed_public_declarations"] == len(names), "inconsistent release counts")
    need(sha(ROOT / "lake-manifest.json") == release["lake_manifest_sha256"], "inconsistent lock fingerprint")
    print(f"PASS: {len(files)} source files; {len(PRODUCTION)} production modules + aggregate; "
          f"{len(names)} indexed public declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", action="store_true", help="ignore only the top-level .git directory")
    args = parser.parse_args()
    try:
        check(args.checkout)
    except (ValueError, KeyError, OSError, csv.Error) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
