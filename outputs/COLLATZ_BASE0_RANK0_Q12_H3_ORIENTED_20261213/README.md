# Rank-zero Q12 H3 in the certified orientation

[CollatzResidualBase0Rank0Q12H3Complete.convergence_iff_exterior](lean/CollatzResidualBase0Rank0Q12H3Complete.lean#L75) preserves every earlier exclusion and reduces convergence to the updated exterior premise. The universal `Remaining0` remains open. The audited `pending44721` theorem places 44721 in that exterior.

The scope is the original Q12 progression at `z=6+16*j`, the H3 branch. The value `t` is taken from the original Y arm at abbreviated clock 63. The orientation requires `t+1=2^k*u` with `k≥3`, `u` odd, and `M=3^(k−2)*u=4*i+3`. In Lean, `k=h+3`. The transferred original index is `aQ(z)`. For this orientation `removed_union_iff` proves that the previously published 52 local source classes, eight new odd classes and 68 final classes exhaust the 128 residues of `i` modulo 128. The eight odd classes are 17, 45, 49, 81, 103, 109, 113 and 127. The final classes consist of the even sources and the odd sources with `i % 32 = 15`. These classes are disjoint.

The physical transport preserves the direction X to Y. Its books include the paths from `Y(f(j))` to `X(i)` at clock `28+h` and from `Y(a(j))` to `Y(i)` at clock `68+h`, together with the original X-side meetings. The new even theorem `transferEvenDiv3` takes `CleanOdd` explicitly. The bridge at `2*aQ(z)` obtains its transfer from two odd sources admitted by `CleanOdd` outside Q12, and the rank-one selector includes the audited alternate routes for 12 and 88. `Base0Q12H3Inputs.evenInputs` supplies the even transfers and the two progressions required by the 15 phase. `whole` uses `OutsideQ`, which the new `Remaining0` supplies through `outsideQ`. These hypotheses supply the transfers used by the derivation.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_Q12_H3_ORIENTED_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays 1,763 new affine `Path` declarations and 18 inherited ledgers used by `transfer94_96` using their original arms, parities, clocks and additive terms. `receipts.json` records the release files, parent receipt graph and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
