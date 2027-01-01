"""One bounded exact replay for the predeclared 92-run clock (251, 158)."""

import json

H = 28_000_000_000_000_000_000
K = 251
D = 158
RUNS = 92
SEED = (
    2917977197351959631651777880825958017777753825312587685792772645426892266491
)
EXPECTED_ENDPOINT = (
    1957542626443593415469414326745178949409415033903372058978637225340399799475
)


def shortcut(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def main() -> None:
    x = SEED
    odd_count = 0
    odd_runs = 0
    previous_was_odd = False
    prior_states_above_seed = True

    for j in range(K):
        # This is exactly the prefix clause of FirstContraction.
        assert 2**j <= 3**odd_count
        prior_states_above_seed &= x >= SEED

        is_odd = bool(x & 1)
        if is_odd and not previous_was_odd:
            odd_runs += 1
        if is_odd:
            odd_count += 1
        previous_was_odd = is_odd
        x = shortcut(x)

    assert 3**odd_count < 2**K
    assert odd_count == D
    assert odd_runs == RUNS
    assert x == EXPECTED_ENDPOINT
    assert x < SEED
    assert prior_states_above_seed

    left = 3**D * (H + 1) ** RUNS
    right = 2**K * H**RUNS
    assert left < right

    print(
        json.dumps(
            {
                "status": "PASS",
                "clock": [K, D],
                "odd_runs": odd_runs,
                "first_coefficient_crossing": True,
                "all_prior_physical_states_at_least_seed": prior_states_above_seed,
                "endpoint": x,
                "endpoint_below_seed": x < SEED,
                "coarse_envelope": True,
                "relative_envelope_margin": f"{(right - left) / right:.12f}",
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
