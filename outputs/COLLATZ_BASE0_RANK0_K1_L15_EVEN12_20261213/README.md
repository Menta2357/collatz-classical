# Rank-zero K1 L15 return extensions

[CollatzResidualBase0Rank0K1L15Even12.convergence_iff_exterior](lean/CollatzResidualBase0Rank0K1L15Even12.lean#L42) reduces Collatz convergence to an exterior transfer premise. It preserves all earlier guards and removes the four certified L15 return families listed below. The universal exterior premise `Remaining0` remains open. The audited `pending34353` theorem places 34353 in its domain.

Each family uses the exact L15 reserve with `H ≥ 18` and `h ≥ 1`. When `R ≡ 1 (mod 4)`, both original trajectories reach the pair `X(b), Y(b)` in the same orientation at abbreviated clock `H+h+25`, with `b = (R−9)/12`.

| Return guard | Lean result |
| --- | --- |
| `b ≡ 1 (mod 4)`, `b mod 32 ∉ {13,15}`, `b mod 128 ∉ {103,127}` | Transfer using the reduced odd exterior or `Direct27`. The first-cut case uses an auxiliary transfer at a phase-five source. |
| `b ≡ 24 (mod 96)` | Transfer through nine admitted odd auxiliary indices. |
| `Paid b` | Physical meeting for finite chains of certified reversals with a direct terminal exit. Each link has clock `k+6`. A reversal can increase the index. |
| `b ≡ 12 (mod 96)` | Transfer through nine admitted odd auxiliary indices, including two routed from phase 103 to phase 19. |

The final integration proves disjointness of the even-12 and adaptive families. The return phase for even-12 is `b ≡ 12 (mod 16)`, while `Paid b` requires `b ≡ 4 (mod 16)`. The Lean theorem `fresh28405776316075569` certifies that this original index belonged to the preceding exterior and is now removed.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_L15_EVEN12_20261213/verify.py
```

The check validates the manifest, pinned source closure and seven Lean 4.21.0 independent-import transcripts. It replays 40 inherited affine path ledgers and four original return controls, including the adaptive control's completed meeting at clock 56. `data/controls.json` lists the six Lean parameters `q, n, d, t, h, δ` for each control. `receipts.json` records the release files, original receipt hashes and audited object hashes.

The `--lean` option rebuilds the pinned source closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
