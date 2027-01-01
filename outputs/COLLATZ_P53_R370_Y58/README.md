# R370 Y58/47 delta over JOB106

This package extends JOB106 at receipt
`f3299fa7bda921dbe19d91a8bb50f53a1ae40c6d7a4bf0f31927aca9b4490a8d`.
The active receipt is
`cc02ddb4c196b5125e8a7e00b91e3862a4f73d029afb2b661cf85342d76ee645`.

`R370Y58Job106.exact_delta` adds precisely
`41589053708906265597 + 630359832643793584128*t` for natural `t`.
The witness is 41589053708906265597. The retained source is
`4934638696906358661 + 74793671549043867648*t`. The X clocks are 17/6
for origin/source, and the Y clocks are 47/58 for source/origin.
`R370Y58Activation.convergence_iff_remaining` preserves the equivalence
with the residual. Rank 523 is preserved and Remaining0 remains open.

The active and comparison receipts certify the same delta over the same
JOB106 parent. This package contains the active implementation and its
necessary sources. Run `python3 outputs/COLLATZ_P53_R370_Y58/verify.py`
from the repository to verify its manifest and import closure.
