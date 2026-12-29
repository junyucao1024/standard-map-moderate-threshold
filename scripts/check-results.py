#!/usr/bin/env python3
"""Check the Challenge types and report the Solution axioms with ordinary Lean."""

import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = "StandardMapModerateThreshold"
TARGETS = [f"{NAMESPACE}.entropy_lower_bound", f"{NAMESPACE}.threshold_bound"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def checks(challenge, names):
    # Keep the definitions in a fresh namespace. Each missing proof is filled
    # by the corresponding Solution theorem, so Lean checks the type as written.
    start = "namespace " + NAMESPACE + "\n"
    end = "end " + NAMESPACE
    if challenge.count(start) != 1 or not challenge.rstrip().endswith(end):
        raise SystemExit("Unexpected Challenge namespace")
    body = challenge.split(start, 1)[1].rsplit(end, 1)[0]
    found = []

    def supply(match):
        name = NAMESPACE + "." + match.group(1)
        found.append(name)
        return match.group(0).removesuffix("sorry") + "exact _root_." + name

    body = re.sub(r"^theorem (\w+) :[^\n]*\n(?:(?!^theorem ).*\n)*?  sorry$",
                  supply, body, flags=re.MULTILINE)
    if sorted(names) != sorted(found) or re.search(r"\bsorry\b", body):
        raise SystemExit("Challenge declarations differ from comparator.json")
    return "\n".join([
        "import Solution",
        "namespace StatementCheck",
        body,
        "end StatementCheck",
        *("#print axioms " + name for name in names),
    ]) + "\n"


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if (set(config) != {"challenge_module", "solution_module", "theorem_names",
                        "definition_names", "permitted_axioms"}
            or config["challenge_module"] != "Challenge"
            or config["solution_module"] != "Solution"
            or config["theorem_names"] != TARGETS
            or config["definition_names"] != []
            or set(config["permitted_axioms"]) != AXIOMS):
        raise SystemExit("Unexpected comparison targets, permitted axioms or options")
    challenge = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    if len(re.findall(r"\bsorry\b", challenge)) != len(TARGETS):
        raise SystemExit("Expected one Challenge placeholder per target")
    source = checks(challenge, TARGETS)
    proc = subprocess.run(
        ["lake", "env", "lean", "-DautoImplicit=false", "--stdin"],
        cwd=ROOT, input=source, text=True, stdout=subprocess.PIPE,
    )
    print(proc.stdout, end="")
    if proc.returncode:
        return proc.returncode

    for name in TARGETS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]",
                          proc.stdout)
        if not match:
            raise SystemExit("Missing axiom report for " + name)
        extra = {a.strip() for a in match.group(1).split(",")} - AXIOMS
        if extra:
            raise SystemExit(f"{name} uses unexpected axioms {sorted(extra)}")
    print(f"Lean checked all {len(TARGETS)} statements and their axiom lists.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
