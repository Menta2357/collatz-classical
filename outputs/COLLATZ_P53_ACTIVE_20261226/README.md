# P53 active reductions through Forward1175ThreeDelta

This Lean 4.21.0 package extends the published DOWN273 release through receipt
`59aa83afa0150376dd979c1387e54f7af49b22653da3a3e050dfe394a8f98c41`.
It records 40 stages and their independent reimport evidence. The final theorem
is `Forward1175ThreeDelta.convergence_iff_remaining`. Rank 523 is preserved,
and the universal residual premise `Remaining0` remains open.

On the support `1803397266583 + 2507653251072*u`, the final active delta removes
exactly the three disjoint parameter classes `u % 16 = 13`, `u % 32 = 17`, and
`u % 2048 = 352`. The catalog of 154 phase-1175 cylinders is included solely
as a required Lean dependency. Its other rows are outside this active cut.
The release ends at this receipt and excludes subsequent integrations.

Run `python3 outputs/COLLATZ_P53_ACTIVE_20261226/verify.py` from the repository
to verify the transport manifest, import graph, source pins, and recorded audit
metadata. The script does not invoke Lean. The included audit modules are the
inputs used for the recorded reimports. Compile the dependencies in the listed
order with Lean 4.21.0, using the repository and a common output directory on
`LEAN_PATH`, to reproduce the reimports.
