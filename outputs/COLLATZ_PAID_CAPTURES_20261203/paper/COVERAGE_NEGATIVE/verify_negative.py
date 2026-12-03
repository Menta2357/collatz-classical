#!/usr/bin/env python3
"""Reproduce the finite tables and exact inequalities for the negative sector."""

import json


THRESHOLDS = {4: 11, 5: 10, 6: 9, 7: 12}
EXPECTED_COUNTS = {
    4: (9, 9, 14, 14, 15, 15),
    5: (11, 11, 12, 12),
    6: (12, 12),
    7: (17, 17, 18, 18),
}
CYCLE = (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34)


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def negative_step(x):
    return x // 2 if x % 2 == 0 else (3 * x - 1) // 2


def orbit_to_repeat(start):
    path = []
    seen = {}
    x = start
    while x not in seen:
        require(len(path) < 64, f"Unclassified negative shadow {start}")
        seen[x] = len(path)
        path.append(x)
        x = negative_step(x)
    split = seen[x]
    return {"preperiod": path[:split], "cycle": path[split:]}


def suffix_candidates(c, length):
    by_shadow = set()
    word_count = 0
    for parity_bits in range(1 << length):
        odd_count = 0
        additive = 0
        for i in range(length):
            if (parity_bits >> i) & 1:
                odd_count += 1
                additive = 3 * additive + (1 << i)
        shadow, remainder = divmod(c + additive, 3 ** odd_count)
        if remainder == 0:
            word_count += 1
            by_shadow.add((shadow, odd_count))
    return word_count, sorted(by_shadow)


def check_uniform_inequalities():
    q = 721
    J = 7 * q + 2
    K = J + 3
    H = 2 ** (11 * q - 1)
    n = 4096 * H - 4633
    require(n > 0 and n % 729 == 0 and (n // 729) % 2 == 1, "N(0)")
    require(pow(4, 2673, 729) == 1, "integrality of all N")
    require(4096 < 6 * 729 and H >= 9, "height bounds for N")
    require(3 ** K - 401 > 6 * 3 ** 11 * H, "short binary clock at q=721")
    require(2187 > 2048, "short binary clock ratio increases")

    denominator = 401 * (J + 4)
    require(3 ** (J - 8) > 6 * H * denominator, "nonperiodic bound at q=721")
    require(2187 * (7 * q + 6) > 2048 * (7 * q + 13), "monotonic ratio at q=721")
    require(7 * 2187 > 7 * 2048, "monotonic ratio margin grows")

    require(tuple(map(negative_step, CYCLE)) == CYCLE[1:] + CYCLE[:1], "cycle 17")
    require(sum(x % 2 for x in CYCLE) == 7 and len(CYCLE) == 11, "cycle clock")
    require(all(set(orbit_to_repeat(x)["cycle"]).isdisjoint(CYCLE) for x in range(1, 17, 2)),
            "small odd shadows cannot reach cycle 17")
    require((3 * 37 - 1) ** 7 > 2 ** 11 * 37 ** 7, "normalized factor for x>=37")
    require(50 ** 10 >= 41 * 51 ** 9, "ten exceptional factors")
    require(7 + 11 * (5 - 3) > 4 * 7 and 41 * 16 > 8 * 51, "b=17,r=3 price")
    require(7 + 11 * (5 - 2) > 5 * 7 and 32 * 17 > 8 * 51, "b=37/41,r=2 price")
    return {
        "first_q": q,
        "nonperiodic_ratio_at_first_q_floor": 3 ** (J - 8) // (6 * H * denominator),
        "periodic_cycle": list(CYCLE),
        "checks": "pass",
    }


def main():
    proofs = check_uniform_inequalities()
    rows = []
    shadows = {}
    for p, limit in THRESHOLDS.items():
        expected_periodic = [(17, 3)] if p < 7 else [(17, 3), (37, 2), (41, 2)]
        for p_next, expected_count in zip(range(p + 1, limit), EXPECTED_COUNTS[p], strict=True):
            count, candidates = suffix_candidates(417 - 2 ** p, p_next)
            require(count == expected_count and len(candidates) == count, (p, p_next, count))
            for b, _ in candidates:
                require(0 < b <= 401, (p, p_next, b))
                if b not in shadows:
                    shadows[b] = orbit_to_repeat(b)
            periodic = [(b, r) for b, r in candidates if not shadows[b]["preperiod"]]
            require(periodic == expected_periodic, (p, p_next, periodic))
            require(all(set(shadows[b]["cycle"]) == set(CYCLE) for b, _ in periodic),
                    (p, p_next, "periodic suffix"))
            rows.append({
                "p": p,
                "p_next": p_next,
                "cutoff": limit,
                "words_checked": 1 << p_next,
                "words_retained": count,
                "candidates": candidates,
                "periodic": periodic,
            })
    require(len(rows) == 16 and len(shadows) == 37, "full finite domain")
    evidence = {
        "status": "PASS_NEGATIVE_SECTOR_PAPER_AND_EXACT_INTEGER_CHECK",
        "scope": "p in {4,5,6,7}, p+1 <= p_next < cutoff, auxiliary odd returns M <= J+3",
        "rows": rows,
        "distinct_shadows": len(shadows),
        "longest_shadow_check": max(len(s["preperiod"]) + len(s["cycle"]) for s in shadows.values()),
        "negative_shadow_orbits": dict(sorted(shadows.items())),
        "uniform_inequalities": proofs,
    }
    print(json.dumps(evidence, indent=2))


if __name__ == "__main__":
    main()
