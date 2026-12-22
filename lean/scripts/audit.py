#!/usr/bin/env python3
"""Check that every theorem of the claim map depends on the three standard Lean axioms only."""
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
# Version 1.00: claim map, comparator settings and axiom reports are compared.
import csv
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def targets() -> list[str]:
    """The theorem names, the same in the claim map and in the comparator settings."""
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8", newline="") as source:
        names = [row["lean_declaration"] for row in csv.DictReader(source, delimiter="\t")]
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if not names or len(set(names)) != len(names) or names != config["theorem_names"]:
        sys.exit("The claim map and comparator.json list different theorems.")
    if set(config["permitted_axioms"]) != STANDARD:
        sys.exit("comparator.json permits other axioms.")
    return names


def reports() -> list[tuple[str, str]]:
    """The axiom reports that Lean prints for PrintAxioms.lean."""
    result = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    return REPORT.findall(result.stdout)


def main() -> None:
    names = targets()
    found = reports()
    if [name for name, _ in found] != names:
        sys.exit("Lean reports a different list of theorems.")
    for name, entries in found:
        extra = {entry.strip() for entry in entries.split(",") if entry.strip()} - STANDARD
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")
    print(f"Checked {len(names)} theorems against the three permitted axioms.")


if __name__ == "__main__":
    main()
