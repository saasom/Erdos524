#!/usr/bin/env python3
"""Check the actual Lean axiom reports for all public release endpoints."""

from pathlib import Path
import re
import sys

EXPECTED = {
    "Erdos.Problem524.cauchyDetUpper",
    "Erdos.Problem524.finiteGaussSmallBallThetaOne",
    "Erdos.Problem524.erdos524_upperEnvelope",
    "Erdos.Problem524.erdos524_theta1_bounds",
    "Erdos.Problem524.erdos524_theta1_liminf",
    "Erdos.Problem524.erdos524_theta1",
    "Erdos.Problem524.erdos524_theta1_exact_liminf",
    "Erdos.Problem524.erdos524_exactConstant",
    "Erdos.Problem524.erdos524_lowerEnvelope_bounds",
    "Erdos.Problem524.erdos524_lowerEnvelope",
    "Erdos.Problem524.erdos524",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(text: str) -> None:
    if re.search(r"\berror:|\bsorryAx\b", text):
        raise ValueError("Lean reported an error or an unfinished proof")
    reports = re.findall(
        r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S
    )
    if len(reports) != len(EXPECTED) or {name for name, _ in reports} != EXPECTED:
        raise ValueError(
            "Missing, duplicate, or unexpected endpoint axiom report: "
            f"got {[name for name, _ in reports]}"
        )
    for name, axes in reports:
        actual = {item.strip() for item in axes.split(",") if item.strip()}
        if actual != STANDARD:
            raise ValueError(f"Unexpected axioms for {name}: {sorted(actual)}")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text())
    print(f"All {len(EXPECTED)} public endpoints use exactly Lean's three standard axioms.")
