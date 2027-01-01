# The sector a ≡ 9 (mod 54)

Let `F(n)` be `n/2` for even `n` and `(3n+1)/2` for odd `n`. For a natural index `i`, write `X(i)=3i+2`, `Y(i)=27i+20`, and `Transfer(i)=C(X(i)) → C(Y(i))`, where `C` means that some iterate reaches 1.

[CollatzResidualBase0Rank0Phase117.convergence_iff_remaining](lean/CollatzResidualBase0Rank0Phase117.lean#L768) reduces Collatz convergence to the updated exterior predicate `Remaining0`. Under that predicate, [transferK1](lean/CollatzResidualBase0Rank0Phase117.lean#L789) proves the transfer for every `9+54*n`. The three disjoint classes are 9, 63 and 117 modulo 162. All preceding exterior filters are retained, and the universal exterior premise remains open.

The class 9 is inherited from LIFT1. For the class 63, two auxiliary transfers replace the inadmissible label and three others handle the reentry at `j ≡ 4 (mod 9)` for `a=63+162*j`. For the class 117, the seven routes partition `a=117+162*j` as follows.

| Class of j | Auxiliary transfers |
| --- | ---: |
| 0 modulo 2 | 5 |
| 1 modulo 4 | 1 |
| 3 modulo 32 | 3 |
| 19 modulo 32 | 2 |
| 7 modulo 16 | 1 |
| 11 modulo 16 | 7 |
| 15 modulo 16 | 10 |

The 117 proof uses 36 physical meetings and 29 auxiliary transfer occurrences outside the entire target sector. Its 72 books retain the starting arm, abbreviated clock, odd count and additive in `2^k F^k(x) = 3^o x + B`. Each logical transfer is used from X to Y.

## Local physical results and obligation rank

- [EvenReturn](lean/Base0K1117EvenReturn.lean#L188) starts from `(M,9M+2)` or its reverse with `M+2=2^(e+1)*v`, `e≥3`, and `v` positive odd. Both books have clock `e+3`. If `3^e*v ≡ 1 (mod 4)` the arms meet. If `3^e*v ≡ 3 (mod 4)`, the output in original arm order is `(9M'+2,M')`, where `M'=(3^(e−1)*v−1)/4`.
- [Neighbors](lean/Base0K63117Neighbors.lean#L70) starts from `(K,9K−1)` with `K=1+2*4^(n+1)*v` and `T=3^(n+2)*v`. The output is `(T+2,T+1)` at clock `2n+3`. For `v>0` it satisfies `2(T+2)<3K`. For `T≡1 (mod 16)` the two arms meet four steps later. The A input `(4+8j,3(4+8j)−4)` reaches `(2+3j,1+3j)` in three steps and meets after four more when `3j≡1 (mod 16)`.
- [Order](lean/Base0K63117Order.lean#L16) assigns obligation rank 1 on the target sector and 0 elsewhere. Under `Lower`, which retains the historical exterior filters and restricts auxiliary transfer hypotheses to a strictly smaller obligation rank, it derives `Remaining0`. It transports the original 63 books to `(7748+19683j,3(7748+19683j)−4)`. For the original 117 index and the exact entry equality `530+729j=K(n,v)`, it supplies both absolute books to the adjacent exit at clock `2n+4`. Its convergence implications use the corresponding `Lower` premise. The odd A family `x=147+256j` reaches the adjacent pair `(83+144j,82+144j)` in four steps and meets at `47+81j` in eight steps from `(x,3x−4)`, with additive terms 125 and 233.

These local statements have the displayed guards. Termination of general inversion sequences remains open.

## Verification

Run the integrity and arithmetic checks from the repository root with Python 3.10 or later.

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_SECTOR54_20261213/verify.py
```

The check validates the manifest, pinned source closure and independent Lean 4.21.0 transcripts. It reconstructs the original 117 arms backwards, replays the fixed affine Lean books forwards, and runs the supplied exact 63 and neighbor controls. `receipts.json` records each original receipt hash and the audited source and object fingerprints. The optional `--lean` rebuilds the pinned sources and reruns the independent audits. This publication reused the audited parent objects.
