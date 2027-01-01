"""Exact independent replay of the bounded H=100000 envelope table."""

from fractions import Fraction
import json

H = 100_000
LOW = 156
HIGH = 2_300
RUNS = 92


def main() -> None:
    failures: list[tuple[int, int]] = []
    worst: tuple[Fraction, int, int] | None = None

    for d in range(LOW, HIGH + 1):
        p = 3**d
        k = p.bit_length()
        left = p * (H + 1) ** RUNS
        right = 2**k * H**RUNS
        if not left < right:
            failures.append((d, k))
        margin = Fraction(right - left, right)
        if worst is None or margin < worst[0]:
            worst = (margin, d, k)

    assert worst is not None
    assert not failures
    print(
        json.dumps(
            {
                "status": "PASS",
                "height": H,
                "odd_runs": RUNS,
                "range": [LOW, HIGH],
                "checked": HIGH - LOW + 1,
                "failure_count": len(failures),
                "worst_d": worst[1],
                "worst_k": worst[2],
                "minimum_relative_margin": f"{float(worst[0]):.16g}",
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
