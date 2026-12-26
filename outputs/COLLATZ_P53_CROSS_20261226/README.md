# P53 active reductions through CrossInverseR1R5Delta

This Lean 4.21.0 package adds 46 audited stages after Forward1175ThreeDelta.
The exact final receipt is
`1330f0b9abfa248112ebcf4ac8249910a5bee0a35f074f068ef207da2e1b863e`.
`CrossInverseR1R5Delta.convergence_iff_remaining` preserves rank 523 and
reduces the residual by the guarded R1 and R5 families in LiveNow outside
the preceding cut. Remaining0 remains open. This does not prove the
Collatz conjecture. The seven of eight classes plus part of the eighth
refer only to the corridor under study.

The phase-1175 catalog in the predecessor package is a dependency.
Only its explicitly integrated classes contribute to the active cut.

Facundo Antelo's [H013, Generalized qn+c Krasikov–Lagarias Operators](https://github.com/fAcuggod/collatz-lab/blob/main/papers/h013/main.tex)
inspired the methodology used to examine inverse branches. This credit
describes the methodological influence on the local work.

Run `python3 outputs/COLLATZ_P53_CROSS_20261226/verify.py` from the repository
to check the manifest, pinned source closure and recorded audit metadata.
The verifier does not invoke Lean.
