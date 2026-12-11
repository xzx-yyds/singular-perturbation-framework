#!/usr/bin/env python3
"""Search locally shipped declaration and module tables; no Lean process needed."""

import argparse
import csv
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def read_tsv(path):
    with path.open(encoding="utf-8", newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact", metavar="NAME", help="case-sensitive qualified declaration")
    parser.add_argument("--module", metavar="SUBSTR", help="case-insensitive module filter")
    parser.add_argument("terms", nargs="*", help="case-insensitive substrings; all must match")
    args = parser.parse_args()
    if not (args.exact or args.module or args.terms):
        parser.error("supply --exact, --module, or at least one search term")
    terms = [term.casefold() for term in args.terms]
    module_filter = (args.module or "").casefold()
    modules = {r["module"]: r for r in read_tsv(ROOT / "docs/Modules.tsv")}
    matches = 0
    for row in read_tsv(ROOT / "DECLARATIONS.tsv"):
        name, mod = row["declaration"], row["module"]
        if args.exact and name != args.exact:
            continue
        if module_filter not in mod.casefold():
            continue
        meta = modules[mod]
        text = " ".join((name, mod, meta["topic"], meta["summary"], meta["keywords"])).casefold()
        if not all(term in text for term in terms):
            continue
        location = meta["path"] + (":" + row["line"] if row["line"] != "0" else "")
        print(f"{name}\t{mod}\t{row['kind']}\t{location}")
        matches += 1
    return 0 if matches else 1


if __name__ == "__main__":
    raise SystemExit(main())
