# R370 Y58/47 row 232

This package extends the active R370 Y58/47 cut at receipt
`cc02ddb4c196b5125e8a7e00b91e3862a4f73d029afb2b661cf85342d76ee645`.
The sealed receipt for row 232 is
`c2f7d7542a92e8e362e318005df9ddff8225fb3babbe8026d16b8aaed1f4d0b9`.

`R370Y58232Active.exact_delta` adds precisely
`1131099875562376657917 + 1891079497931380752384*t` for natural `t`,
with witness 1131099875562376657917. The retained source is
`134207651250809339781 + 224381014647131602944*t`. The X clocks are
17/6 for origin/source and the Y clocks are 47/58 for source/origin.
`R370Y58232Active.remaining_iff` gives the equivalence with the parent's
residual. Rank 523 is preserved and Remaining0 remains open.

Run `python3 outputs/COLLATZ_P53_R370_Y58_ROW232/verify.py` from the
repository to check the manifest and import closure. It does not invoke Lean.
