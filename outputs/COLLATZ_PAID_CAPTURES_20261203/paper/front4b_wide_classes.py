#!/usr/bin/env python3
"""Count disjoint covered classes of the historical wide e=2 cylinder."""
import json


def step(x):
    numerator = 3*x+1
    valuation = (numerator & -numerator).bit_length()-1
    return numerator >> valuation, valuation


def classify(z):
    x, delta = step(z)
    if delta >= 4:
        return "delta_at_least_four"
    y, a = step(x)
    if delta == 3 and a >= 3:
        return "three_then_at_least_three"
    if delta == 3 and a == 2 and step(y)[1] >= 2:
        return "three_two_then_at_least_two"
    if delta == 2 and a >= 4:
        return "two_then_at_least_four"
    if delta == 2 and z % 512 == 273:
        return "two_three_three"
    if delta == 1 and a >= 6:
        return "one_then_at_least_six"
    return "remaining"


def main():
    # The affine progression and the worst-case power 2^9 determine all
    # tested exact valuations and lower thresholds. There are no later
    # orbital observations in the finite classification.
    z1 = 1580030397783040240596696224776142009895079334484241
    slope = 2*3**96
    groups = {}
    for t in range(256):
        name = classify(z1+slope*t)
        groups.setdefault(name, []).append(t)
    count = {name: len(residues) for name, residues in sorted(groups.items())}
    expected = {
        "delta_at_least_four": 32,
        "three_then_at_least_three": 8,
        "three_two_then_at_least_two": 4,
        "two_then_at_least_four": 8,
        "two_three_three": 1,
        "one_then_at_least_six": 4,
        "remaining": 199,
    }
    if count != expected:
        raise ValueError(f"Unexpected count: {count}")
    print(json.dumps({
        "period_in_t": 256,
        "scope": "u = u1 + 2^77*t, Z = T^95(N)",
        "covered_classes": 256-count["remaining"],
        "counts": count,
        "residues": dict(sorted(groups.items())),
    }, indent=2))


if __name__ == "__main__":
    main()
