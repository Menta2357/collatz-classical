# Rank-zero K1 L15 EXIT147 and Q9

[CollatzResidualBase0Rank0K1Q9.convergence_iff_exterior](lean/CollatzResidualBase0Rank0K1Q9.lean#L22) keeps every earlier guard and adds the EXIT147 and Q9 exclusions. The universal exterior premise `Remaining0` remains open. The audited `pending44721` theorem places 44721 in its domain.

## EXIT147

Under the exact L15 reserve with `H ≥ 18`, `h ≥ 1` and `R ≡ 1 (mod 4)`, the original arms reach `X(b), Y(b)` in order at abbreviated clock `H+h+25`. [The EXIT147 proof](lean/Base0K1Exit147.lean#L35) covers finite certified reversal chains whose last reversal reaches `c = 147+384*z`. Both arms from `c` meet after seven steps at `281+729*z`. Each reversal takes `k+6` steps and swaps the arms. The resulting transfer uses the physical meeting alone. The Lean proof also shows that this family is disjoint from `Paid`. Termination of arbitrary reversal sequences remains open.

The original index `18758172939108191793` passes the preceding exterior guards and has a certified meeting at clock 62 at `22611647685846710`.

## Q9

For every natural `z`, Q9 removes the original index `a = 34353+695784701952*z` using the smaller eligible source `b = 4293+86973087744*z`. The two X arms meet at clocks 13 and 10. The two Y arms meet at clocks 33 and 30. The Lean theorem `sourceTransfer` obtains `Transfer (b z)` from the reduced `Remaining0` at that source or from `Direct27` when it applies. `transferFamily` takes the same two arguments, `rem : Remaining0` and `z : Nat`, and yields `Transfer (a z)`. The theorem `fresh` establishes the new exclusion for the entire progression, with `fresh34353` as its control at `z=0`.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_L15_EXIT147_Q9_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays six affine path ledgers and the two full EXIT147 control paths, including their parities, clocks and additive terms. `receipts.json` records the release files, original receipt hashes and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
