# A11 443 and 205 exterior reductions

[CollatzResidualBase0Rank0A11443.convergence_iff_remaining](lean/CollatzResidualBase0Rank0A11443.lean#L26) reduces Collatz convergence to the updated exterior premise. The exact gain is the part of `i ≡ 443 (mod 2048)` that passed the previous admission filters and lies outside the already certified A11 favorable phase. `fresh4539` certifies the gain and `pending973` keeps 973 in the exterior. The universal `Remaining0` remains open.

[Base0A11443.transferFamily](lean/Base0A11443.lean#L328) uses the new exterior premise to prove transfer at `a=443+2048*q` when `a % 3 ≠ 2`. From the original X and Y arms it uses the smaller index `b=221+1024*q`. The two X paths meet at `749+3456*q` at clocks 4 and 3. The two Y paths meet at `632+2916*q` at clocks 9 and 8. The original arms keep their odd counts 2 and 3 and their additive terms 5 and 97 respectively.

The exceptional source case `q ≡ 25 (mod 27)` meets the previously excluded sector `9 mod 54`. The proof reuses the LIFT1, 63 and even 117 physical books and derives their auxiliary transfers from the new exterior. For the other source cases it uses the new exterior, `Direct27`, or the certified neighbor transfer under the respective guards. The integration preserves the distinct A11 favorable exclusion.

## Cut205

[CollatzResidualBase0Rank0A11Cut205.convergence_iff_remaining](lean/CollatzResidualBase0Rank0A11Cut205.lean#L16) keeps the A11 favorable and 443 exclusions. Its only additional filter is `i % 256 ≠ 205`. The gain is the part of `205 mod 256` that still passed all preceding filters. `fresh973` certifies the gain at 973, and `pending2845` puts 2845 in the new exterior.

For `a=205+256*t`, the transfer uses `b=115+144*t`. The two X paths meet at `587+729*t` after 8 and 4 steps. The Y paths meet at `3125+3888*t` after 4 and 0 steps, preserving the original Y book and the identity at `Y(b)`. The source transfer uses the reduced exterior or the certified direct or favorable transfer when applicable. The complete exterior premise remains open.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_A11_443_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays eight new affine paths and the 42 inherited paths used in the 443 proof. `receipts.json` records the release files, parent receipt graph and audited object hashes. The optional `--lean` rebuilds the pinned closure and reruns the independent audits.
