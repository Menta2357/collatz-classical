# A11 favorable reduction and internal rank

## Favorable reduction

[CollatzResidualBase0Rank0A11Favorable.convergence_iff_remaining](lean/CollatzResidualBase0Rank0A11Favorable.lean#L54) preserves the Phase117 exterior filters and adds exactly the exclusion defined by `Removed`. For an index `a=r+2048*q` in one of the 12 certified A11 rows, it requires `a % 3 ≠ 2` and `a % 27 ≠ 9`. If the row gives the pair `(3s+2,s)` at abbreviated clock 11 from the original X and Y arms, the remaining guard is `s+1=2^h*u` with `u` odd and `3^h*u ≡ 3 (mod 4)`.

[A11Favorable.bankBooks](lean/A11Favorable.lean#L331) gives two books at the same terminal `(3*(3^h*u)−1)/4` and clock `13+h`, retaining both odd counts and additive terms. The meeting yields the transfer used by the integration. `fresh1387` certifies the gain at 1387, and `pending973` keeps 973 in the exterior. The universal `Remaining0` remains open.

## Internal rank

[A11RankGraph](lean/A11RankGraph.lean) certifies strict descent on the 16 guarded constructors of `Step`. The rank is `3k` for `K(k)`, `x` for `A(x)`, `2b` for `D(b)`, and `2m` for `M(m)`. Orientation is stored separately. The `D → M` and `M → M` constructors exchange the arms.

For any walk of `n` internal edges, `walk_bound` proves `score(final)+n ≤ score(initial)`. The `D → M` constructor requires `2 ≤ h ≤ 6`, and the `M → M` constructor requires `3 ≤ e ≤ 7`. The control with `e=8` and `v=539` lies beyond that constructor and raises the score from `551932` to `589396`. Obligations after leaving the graph remain open. The rank certificate is independent of the favorable reduction.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_A11_RANGO_KADM_20261213/verify.py
```

The check validates the manifest, pinned imports and independent Lean 4.21.0 transcripts. It replays all 24 affine arms of the favorable bank and the 26 preselected two-arm controls of the rank graph. The latter cover all allowed values of the bounded exponents. `receipts.json` records the release files, parent receipt hashes and audited object hashes. The optional `--lean` rebuilds the pinned source closure and reruns the independent audits.
