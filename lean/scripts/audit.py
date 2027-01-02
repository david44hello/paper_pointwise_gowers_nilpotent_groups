#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the twenty-one compared targets, source hygiene, and thirty-five axiom reports."""
import csv
import json
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def load_claims():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    compared = config["theorem_names"]
    if set(config["permitted_axioms"]) != STANDARD:
        raise ValueError("Unexpected allowed axioms")
    if len(set(compared)) != 21 or len(compared) != 21:
        raise ValueError("Expected twenty-one distinct comparator targets")
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    mapped_compared = [row["declaration"] for row in rows if row["comparator"] == "yes"]
    if mapped_compared != compared:
        raise ValueError("The claim map and comparator targets differ")
    all_decls = [row["declaration"] for row in rows]
    if len(all_decls) != 35 or len(set(all_decls)) != 35:
        raise ValueError("Expected thirty-five distinct claim map declarations")
    return compared, set(all_decls)


def check_source(compared):
    proof = ROOT / "NilpotentGowers"
    paths = [ROOT / "NilpotentGowers.lean", ROOT / "PrintAxioms.lean", *proof.rglob("*.lean")]
    for path in paths:
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp)\b|debug\.skipKernelTC", text):
            raise ValueError(f"Unexpected proof token in {path.relative_to(ROOT)}")
    challenge = (ROOT / "RegistryChallenge.lean").read_text(encoding="utf-8")
    if re.search(r"\b(?:admit|native_decide|axiom|unsafe|implemented_by|extern|csimp)\b|debug\.skipKernelTC", challenge):
        raise ValueError("Unexpected forbidden token in RegistryChallenge.lean")
    if challenge.count(":= by sorry") != len(compared):
        raise ValueError(f"Expected {len(compared)} open reference statements, found {challenge.count(':= by sorry')}")


def check_output(text, expected_set):
    reports = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text)
    seen = [name for name, _ in reports]
    if len(seen) != len(expected_set) or set(seen) != expected_set:
        raise ValueError(f"Missing, extra or duplicate axiom reports ({len(seen)} vs {len(expected_set)})")
    for name, dependencies in reports:
        unexpected = set("".join(dependencies.split()).split(",")) - STANDARD
        if unexpected:
            raise ValueError(f"Unexpected dependencies of {name} {unexpected}")


def test():
    compared, _ = load_claims()
    check_source(compared)
    sample = "'test' depends on axioms: [propext, Classical.choice,\n Quot.sound]"
    check_output(sample, {"test"})
    for invalid in ("", sample + sample, sample.replace("propext", "sorryAx")):
        try:
            check_output(invalid, {"test"})
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")


def main():
    if sys.argv[1:] == ["--test"]:
        test()
        return
    if sys.argv[1:] == ["--scan"]:
        compared, _ = load_claims()
        check_source(compared)
        return
    if sys.argv[1:]:
        raise SystemExit("Usage: audit.py [--test|--scan]")
    _, all_decls = load_claims()
    output = sys.stdin.read()
    sys.stdout.write(output)
    check_output(output, all_decls)


if __name__ == "__main__":
    main()
