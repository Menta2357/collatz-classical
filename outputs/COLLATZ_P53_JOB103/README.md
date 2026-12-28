# JOB103 phase-1021 Gap15 delta

This package extends JOB102 (commit 18baace915a9c7d7600c03deff5680f56b71749b)
with four Lean modules. The active receipt is
`49ee4225be762db5a8a944251f425e1098dc0c9b770fb9de46164b39726f9fd4`.
The exact delta is `Job103Phase1021Gap15Delta.exact_delta_after_active`.

For `i = 29693 + 262144*v`, the Gap15 guard requires natural numbers
`a,z,q` with `20066 + 177147*v = 4^a*z` and `3^a*z = 474 + 1024*q`.
The new cut also requires LiveNow and exclusion from JOB102. The two
physical arms meet after `28+2*a` steps each at `38+81*q`.
The fresh witness is 329282557. Rank 523 is preserved and Remaining0
remains open.

Run `python3 outputs/COLLATZ_P53_JOB103/verify.py` from the repository
to verify the transport manifest and the four-module import delta.
The verifier reads recorded audit evidence and does not invoke Lean.
