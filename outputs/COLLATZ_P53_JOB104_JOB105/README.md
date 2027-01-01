# JOB104 and JOB105 phase-1021 deltas

This package extends JOB103 (commit 54ff6b3d643899380a3036840512fb3e9ff22754).
JOB104 adds the Gap15Even support intersected with LiveNow and the
complement of JOB103, with fresh witness 5629572093.
JOB105 adds the Gap3 projection support intersected with LiveNow and the
complement of JOB104, with fresh witness 200466789373.
The exact guards, artifact hashes and recorded independent audits are in
`receipts.json`. The final active receipt is
`c635de80226a761cefadb4f16ea912fcfd9aa5fdc998df190e8be346a55e0339`.
Rank 523 is preserved and Remaining0 remains open.

Run `python3 outputs/COLLATZ_P53_JOB104_JOB105/verify.py` from the repository
to verify the transport manifest and the closed import delta.
The verifier does not invoke Lean.
