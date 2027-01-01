# Rank-zero Q12 H5/H4 and guarded H3

[CollatzResidualBase0Rank0Q12H4H3_52.convergence_iff_exterior](lean/CollatzResidualBase0Rank0Q12H4H3_52.lean#L25) preserves all earlier guards and adds three successive exclusions under the reduced exterior transfer premise. `Remaining0` remains open, and `pending44721` places 44721 in the remaining exterior.

- **H5 and H4 with zero reserve after the cut.** On the original Q12 progression `aQ(z)=44721+93386641873154605056*z`, the first integration removes `(z % 32 = 30 and z % 4096 ≠ 862) or z % 64 = 14`. This is 191 new residue classes modulo 4096 after the earlier `862 mod 4096` exclusion. The `14 mod 64` guard is the exact H4 branch whose Y value is even at original clock 65.
- **H4 with positive reserve after the cut.** The next exclusion is exactly `z % 64 = 46`. The two proved suffixes use the endpoints selected by the phase of `L=3^k*c` given `t(n)+1=2^k*c` with `c` odd. The absolute Y clocks are `66+k` and `10+k` in the normal phase, and `67+h` and `27+h` in the shifted phase with `h=k−1`.
- **Guarded H3.** Here `z=6+16*j`. The removed family requires `t(j)+1=2^(h+3)*u`, `u` odd, `3^(h+1)*u=4*i+3` and the auxiliary source guard `G(i)`. The 52 residues are classes of the source `i` modulo 128. The absolute books lead from `Y(f(j))` to `X(i)` at `28+h`, and from the original `Y(a(j))` to `Y(i)` at `68+h`. The orientation uses `Transfer i` from X to Y. This proof includes a witness with `i > a(j)` and obtains `Transfer i` by its exterior guard or `Direct27`.

The integrations verify freshness and disjointness against the earlier exclusions. Q12 indices outside the certified guards remain in the exterior.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_Q12_H5_H4_H3_52_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays 70 fixed affine books, numerical controls for both H4 endings, and both absolute H3 witness books. `receipts.json` records the release files, original receipt hashes and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
