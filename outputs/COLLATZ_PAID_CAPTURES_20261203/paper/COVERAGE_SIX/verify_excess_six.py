#!/usr/bin/env python3
"""Verify the two extra odd departures and replay the sharpness witness."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys


SIBLINGS = Path(__file__).resolve().parent.parent
FOUR = SIBLINGS / "COVERAGE_FOUR"
NEGATIVE = SIBLINGS / "COVERAGE_NEGATIVE"
PINS = {'RESULTADO.md': '8a61c31308f0b0d5ec27df862aa8abab28581dee88125f784d8cce1bc7df48a6', 'verify_excess_four.py': 'ef75b02c2e153df5dd652c65ffd312c32e857f02c55c135cd42e815c330561d3', 'EVIDENCIA.json': '7cd965a51f76e10c567764bdbbdcad7142cf7bde64d5d5cfdc7ed6ffb9eaa45f'}
SMALL_CASES = ((5, 0, (46, 33, 36)), (6, 0, (69, 49, 54)), (6, 1, (42, 30, 33)))
Q0 = 721


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def checked_parent(four_dir, negative_dir):
    for name, digest in PINS.items():
        require(sha256((four_dir / name).read_bytes()).hexdigest() == digest, f"Changed parent: {name}")
    parent = four_dir / "verify_excess_four.py"
    flags = ["-B", "-O"] if sys.flags.optimize else ["-B"]
    result = subprocess.check_output([sys.executable, *flags, str(parent),
                                      "--parent-dir", str(negative_dir)])
    require(result == (four_dir / "EVIDENCIA.json").read_bytes(), "Four-odd parent replay")
    return runpy.run_path(str(parent))


def height_coefficient(d, z):
    return Fraction(4096, 729) * Fraction(3, 2) ** d * Fraction(3, 5) ** z


def residue_table(phases, first_hit):
    evidence = []
    matches = []
    require(pow(2, 486, 729) == 1, "Uniformity in the parameter q")
    for d, z, thresholds in SMALL_CASES:
        modulus = 3 ** d
        ceiling = height_coefficient(d, z)
        required = {0} if z == 0 else {pow(2, i - 7, modulus) * 3 ** (6 - i) % modulus
                                          for i in range(1, 6)}
        for (b, r, _, scale), threshold in zip(phases, thresholds, strict=True):
            per_a = Fraction(19 * scale, 20 * b)
            slope = threshold * per_a - ceiling
            margin = 81 * slope - (threshold - 1)
            require(81 * per_a > 1 and margin > 0 and slope > 0, (d, z, b, "Price margin"))
            candidates = []
            for a in range(1, threshold):
                hit = first_hit(a, b)
                if hit is None:
                    continue
                s0, h0 = hit
                offset, remainder = divmod(5 - r - h0, 7)
                if remainder:
                    continue
                require(Q0 + offset >= 0, "Nonnegative number of turns")
                s = s0 + 11 * (Q0 + offset)
                residue = (pow(2, s, modulus) - a + 1) % modulus
                candidates.append([a, s0, h0, residue])
                if residue in required:
                    matches.append((d, z, b, r, a, s0, h0))
            evidence.append({
                "d": d,
                "z": z,
                "b": b,
                "r": r,
                "ceiling_in_H": str(ceiling),
                "threshold": threshold,
                "margin_at_H81": str(margin),
                "allowed_residues": sorted(required),
                "candidates_a_s0_h0_residue": candidates,
            })
    require(matches == [(6, 0, 17, 3, 62, 5, 2)], "Unique small modular match")
    require(Fraction(2, 3) ** 6 * 64 == Fraction(4096, 729)
            and Fraction(2, 3) ** 6 * 61 == Fraction(3904, 729)
            and 4633 - 3904 == 729, "The unique match starts at N itself")
    return evidence


def valuation_two(x):
    require(x > 0, "Positive valuation input")
    return (x & -x).bit_length() - 1


def verify_frontier(J, H):
    N, remainder = divmod(4096 * H - 4633, 729)
    require(remainder == 0 and N % 2 == 1, "Seed N")
    p = valuation_two(3 ** (J + 2) - 139)
    numerator = 3 ** (J + 3) - (417 - 2 ** p)
    p_next = valuation_two(numerator)
    W = numerator >> p_next
    require((p, p_next) == (4, 5), "Frontier witness is in the negative sector")
    smaller, remainder = divmod(2 * N - 1, 3)
    require(remainder == 0 and 0 < smaller < N and smaller % 2 == 1
            and 3 * smaller + 1 == 2 * N, "Smaller source leads to N in one odd return")
    state = N
    divisions = 0
    for _ in range(J + 9):
        step_numerator = 3 * state + 1
        valuation = valuation_two(step_numerator)
        state = step_numerator >> valuation
        divisions += valuation
    require(state == W and divisions == 7947, "The stipulated seed reaches W")
    return {
        "q": Q0,
        "J": J,
        "p": p,
        "p_next": p_next,
        "original_returns": J + 9,
        "original_divisions": divisions,
        "smaller_source": "(2*N-1)/3",
        "smaller_source_returns": J + 10,
        "smaller_source_divisions": divisions + 1,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--four-dir", type=Path, default=FOUR)
    parser.add_argument("--negative-dir", type=Path, default=NEGATIVE)
    paths = parser.parse_args()
    parent = checked_parent(paths.four_dir.resolve(), paths.negative_dir.resolve())
    J = 7 * Q0 + 2
    H = 2 ** (11 * Q0 - 1)
    require(3 ** (J - 8) > 65 * H * 401 * (J + 4), "Nonperiodic price bound at q=721")
    require(height_coefficient(6, 0) == 64, "Maximum price ceiling")
    even_bounds = [height_coefficient(5, 1), height_coefficient(6, 2)]
    require(even_bounds == [Fraction(128, 5), Fraction(576, 25)]
            and all(bound < Fraction(256, 9) for bound in even_bounds), "Ceilings with extra even steps")
    print(json.dumps({
        "status": "PASS_NEGATIVE_SECTOR_UP_TO_J_PLUS_NINE_WITH_SHARPNESS_WITNESS",
        "scope": "p in {4,5,6,7}, p+1 <= p_next < cutoff, auxiliary odd returns M <= J+9",
        "four_parent_sha256": PINS,
        "four_parent_replayed_byte_for_byte": True,
        "max_removed_odd_steps": 6,
        "many_even_price_coefficients_in_H": [str(bound) for bound in even_bounds],
        "small_phase_checks": residue_table(parent["PHASES"], parent["first_hit"]),
        "single_compatible_small_phase_source": "N",
        "sharpness_witness": verify_frontier(J, H),
    }, indent=2))


if __name__ == "__main__":
    main()
