# Rank-zero RESERVA15 and CORTE58/Q12

[CollatzResidualBase0Rank0Corte58Q12.convergence_iff_exterior](lean/CollatzResidualBase0Rank0Corte58Q12.lean#L23) preserves all previous guards and adds the RESERVA15, CORTE58 and Q12 exclusions described below. The universal exterior premise `Remaining0` remains open. The audited `pending44721` theorem places 44721 in its domain.

- **RESERVA15.** Within the original K1 coordinates `a = 3249+3456*q`, the full divisibility guard `32768 ∣ (687+729*q)` is equivalent to `q = 21305+32768*j`. The transfer passes through three smaller eligible sources. The four affine meetings retain the X and Y arms and the final Y identity at clock zero. The integration certifies the fresh index `300125745`.
- **CORTE58.** For `a58(s) = 216853273223859761+288230376151711744*s`, only `s mod 27 ≠ 4` is removed. The other residue is precisely the overlap with K1. The transfer uses one smaller eligible source with X clocks 58/26 and Y clocks 56/24 from the original and the source. `fresh58_2` witnesses genuine gain.
- **Q12.** At `aQ(z) = 44721+93386641873154605056*z`, the original 60-step Y prefix gives `V(z) = 1414790+3^45*z`. The guard `h = ν₂(V(z)) ≥ 12` is equivalent to `z ≡ 862 (mod 4096)`. The two proved subfamilies have `z = 862+8192*j` for `h ≥ 13` and `z = 4958+8192*j` for `h = 12`. The transfers use three and five smaller eligible sources, respectively, and the original X/Y clocks are 66/72 in both. The integration proves the exact Q12 exclusion and its disjointness from CORTE58.

All transfers use the stated exterior premise after the new exclusions, with a direct transfer when the applicable `Direct27` guard holds. The other Q12 indices remain in the exterior.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_RESERVA15_CORTE58_Q12_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays all 34 affine path ledgers against the certified Lean signatures and checks the physical orientation, both coefficients, parity words, clocks and additive terms. `receipts.json` records the release files, original receipt hashes and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
