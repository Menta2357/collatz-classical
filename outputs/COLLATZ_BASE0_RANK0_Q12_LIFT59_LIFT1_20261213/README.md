# LIFT59 and LIFT1 exterior reductions

[CollatzResidualBase0Rank0Q12Lift1.convergence_iff_remaining](lean/CollatzResidualBase0Rank0Q12Lift1.lean#L57) reduces Collatz convergence to `Remaining0 = Base0Lift1Direct.Exterior1`. Its last filter excludes exactly the odd indices congruent to 9 modulo 81, or `a1(n)=9+162*n` for natural `n`. The LIFT59 filter is retained in the statement. Its support is contained in the LIFT1 progression. The new `fresh9` theorem certifies the gain at 9, and `pending63` puts 63 in the remaining exterior. The universal exterior premise is open.

- **LIFT59.** [The conditional transfer](lean/Base0Lift59Direct.lean#L184) applies to `a59(p)=44721+81*2^59*p` for all natural `p` under `Exterior59`. For even `p`, it reuses the eight uniform Q12 books with their original clocks. For odd `p`, the four pairs of clocks are 14/18, 58/20, 20/8 and 0/46. The clock-46 Y book has 31 odd steps and additive term `2275211881719275`. The integration certifies a new index `46693320936577347249` relative to the preceding Q12 support.
- **LIFT1.** [The conditional transfer](lean/Base0Lift1Direct.lean#L135) applies to every `a1(n)` under `Exterior1`, using the original X and Y paths and three odd sources in phase 1 modulo 3. The four pairs of clocks are 1/9, 8/11, 0/3 and 15/1. The original Y reaches `395+6561*n` with clock 1, one odd step and additive term 1. `transferPower` covers `44721+81*2^k*p` for every `k≥1`, while `transferBoundary` covers `k=0` for even `p`.

Each proof obtains auxiliary transfers from its own reduced exterior or from `Direct27` at admitted sources. Restoration uses these same transfers on the newly excluded support.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_Q12_LIFT59_LIFT1_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It replays eight books for each new route and the eight inherited even-`p` books, including both affine coefficients, parities, clocks and additive terms. Both path modules are pinned and covered by their respective direct module's audit. `receipts.json` records the release files, parent receipt graph and audited object hashes.

The `--lean` option rebuilds the pinned closure and reruns the independent audits with Lean 4.21.0. This release reused the audited parent objects.
