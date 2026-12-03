#!/usr/bin/env python3
"""Replay the original suffix decoder and verify the four-odd extension."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import subprocess
import sys


PARENT = Path(__file__).resolve().parent.parent / "COVERAGE_NEGATIVE"
PINS = {'RESULTADO.md': 'b47b94e7f5df6c7c17e532a5be5da682684433528d0c99e72245a8c2901f58fd', 'verify_negative.py': '4c39c7d5fbd5d2f8522bc6b3162b8ce6898bfe31c7331b9814b897f6957fd4c9', 'EVIDENCIA.json': '1354c9d1549a7a336b946763ca85755765f787060bf23dd27a5dd229d85908f8'}
PHASES = ((17, 3, 31, 17), (37, 2, 23, 52), (41, 2, 25, 52))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def checked_parent(path):
    for name, digest in PINS.items():
        require(sha256((path / name).read_bytes()).hexdigest() == digest, f"Changed parent: {name}")
    flags = ["-B", "-O"] if sys.flags.optimize else ["-B"]
    result = subprocess.check_output([sys.executable, *flags, str(path / "verify_negative.py")])
    require(result == (path / "EVIDENCIA.json").read_bytes(), "Parent decoder replay")
    return json.loads(result)


def first_hit(start, target):
    state = start
    visited = set()
    odd_steps = 0
    while state != target and state not in visited:
        require(len(visited) < 64, f"Unclassified first access: {start}, {target}")
        visited.add(state)
        if state % 2:
            odd_steps += 1
            state = (3 * state - 1) // 2
        else:
            state //= 2
    if state == target:
        return len(visited), odd_steps
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent-dir", type=Path, default=PARENT)
    parent = checked_parent(parser.parse_args().parent_dir.resolve())
    require(len(parent["rows"]) == 16, "Complete suffix table")
    require(all(row["p_next"] <= 11 for row in parent["rows"]), "Suffix length bound")
    periodic = {tuple(pair) for row in parent["rows"] for pair in row["periodic"]}
    require(periodic == {(b, r) for b, r, _, _ in PHASES}, "Periodic suffix table")

    q = 721
    J = 7 * q + 2
    H = 2 ** (11 * q - 1)
    minimum_H = 81
    start_bound = Fraction(81, 16) * Fraction(4096, 729)
    require(start_bound == Fraction(256, 9), "Maximum start height")
    require(H >= minimum_H and J - 8 > 0, "Valid cut at the first parameter")
    nonperiodic_ratio = Fraction(3 ** (J - 8), H * 401 * (J + 4))
    require(nonperiodic_ratio > 29 > start_bound, "Nonperiodic price bound at q=721")
    require(2187 * (7 * q + 6) > 2048 * (7 * q + 13) and 2187 > 2048,
            "Monotonicity of the nonperiodic bound")

    require(2 ** 11 * 1000 ** 7 < 2973 ** 7, "Upper bound for normalized factor denominator")
    require((3 * 37 - 1) ** 7 > 2 ** 11 * 37 ** 7, "All odd x >= 37")
    exceptional_product = prod(min(Fraction(1), Fraction(1000 * (3 * x - 1), 2973 * x))
                               for x in range(17, 37, 2))
    require(exceptional_product > Fraction(19, 20), "Ten exceptional factors")

    phase_evidence = []
    for b, r, minimum_a, scale in PHASES:
        first_access = []
        compatible = []
        for a in range(1, minimum_a + 1):
            hit = first_hit(a, b)
            if hit is None:
                continue
            steps, odds = hit
            first_access.append([a, steps, odds])
            if odds % 7 == (5 - r) % 7:
                compatible.append(a)
        require(compatible == [minimum_a], f"First-entry phase: b={b}, r={r}")
        require(2 ** (7 + 11 * (5 - r)) > scale ** 7, f"Cycle scale: b={b}")
        per_a = Fraction(19 * scale, 20 * b)
        require(per_a * minimum_H > 1, f"Positive price multiplier: b={b}")
        slope = minimum_a * per_a - start_bound
        margin = slope * minimum_H - (minimum_a - 1)
        require(slope > 0 and margin > 0, f"Uniform price margin: b={b}")
        phase_evidence.append({
            "b": b,
            "r": r,
            "first_access_a_steps_odd_steps": first_access,
            "minimum_compatible_a": minimum_a,
            "scale_lower_bound": scale,
            "lower_price_coefficient_in_H": str(minimum_a * per_a),
            "price_margin_at_H81": str(margin),
        })

    print(json.dumps({
        "status": "PASS_NEGATIVE_SECTOR_UP_TO_J_PLUS_SEVEN",
        "scope": "p in {4,5,6,7}, p+1 <= p_next < cutoff, auxiliary odd returns M <= J+7",
        "parent_sha256": PINS,
        "parent_replayed_byte_for_byte": True,
        "suffix_rows": len(parent["rows"]),
        "parity_words": sum(row["words_checked"] for row in parent["rows"]),
        "retained_words": sum(row["words_retained"] for row in parent["rows"]),
        "distinct_shadows": parent["distinct_shadows"],
        "max_removed_odd_steps": 4,
        "max_start_coefficient_in_H": str(start_bound),
        "nonperiodic_lower_ratio_at_q721_floor": int(nonperiodic_ratio),
        "exceptional_factors_lower_product": str(exceptional_product),
        "periodic_phases": phase_evidence,
    }, indent=2))


if __name__ == "__main__":
    main()
