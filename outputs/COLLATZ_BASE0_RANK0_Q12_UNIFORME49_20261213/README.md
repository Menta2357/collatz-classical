# Uniform reduction for all of Q12

[CollatzResidualBase0Rank0Q12Uniforme.convergence_iff_remaining](lean/CollatzResidualBase0Rank0Q12Uniforme.lean#L27) proves that Collatz convergence is equivalent to the exterior transfer premise `Remaining0 = Base0Q12H3Leaves.OutsideQ`. The latter retains its earlier exterior guards and excludes the whole progression `aQ(z)=44721+93386641873154605056*z` for natural `z`. The new `pending9` theorem certifies that 9 remains in the exterior. Both the former control 44721 and `aQ(1)` are now removed.

[Base0Q12Uniforme49.transferFamily](lean/Base0Q12Uniforme49.lean#L125) proves the transfer for every `z` under `OutsideQ`. The proof uses `CleanOdd` derived from `OutsideQ` to obtain the transfers at the three affine indices `b,c,u`, all outside Q12. It uses those transfers from X to Y. In the restoration proof, an input on Q12 uses the uniform route and an input outside Q12 uses the exterior premise at that index.

| Physical arms | Abbreviated clocks |
| --- | --- |
| `X(aQ(z))` and `X(b)` | 14 / 18 |
| `Y(b)` and `X(c)` | 58 / 12 |
| `Y(c)` and `X(u)` | 18 / 14 |
| `Y(u)` and `Y(aQ(z))` | 3 / 49 |

Both original trajectories retain their parity histories. The Y trajectory from `Y(aQ(z))` has 34 odd steps and additive term `62767726945796041` in 49 abbreviated steps. The final meeting is at `35771462+74696696580445770553344*z`. The dependency chain keeps the certified H2 and H1 reductions for `z ≡ 2 (mod 8)` and `z ≡ 0 (mod 4)`; these stages overlap the uniform domain and contribute no additional coverage beyond it. The exterior premise remains open.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_Q12_UNIFORME49_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays 34 fixed affine path ledgers and checks the four uniform meetings, their original X/Y histories and the exterior source guards. The H2 prefix is a separate pinned source covered by the H2 Fusion import audit. `receipts.json` records the release files, parent receipt graph and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
