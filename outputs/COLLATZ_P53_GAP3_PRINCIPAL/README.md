# GAP3 principal after R370 positive height

This delta extends the active positive-height receipt
`bb8168952cb3ba438ba593a4d7ab8eea35f14ec73d1ed278229dae702e7a5eb8`.
Its active receipt is
`7ea4fad6c5f3c25cb1fa8daf925cb7302bd1520c9ddfeac5f3a956cc9651ebb8`.

`Gap3PrincipalAfterHeight.exact_delta` adds the principal GAP3 support
intersected with LiveNow and the complement of the active positive-height
cut. For `i=29693+262144*v`, the support requires natural `a,z,t` with
`20066+177147*v=4^a*z` and `3^a*z=177778+262144*t`. The two supports are
separated by their residues modulo 262144. The fresh witness is 80207705085.
Rank 523 is preserved and Remaining0 remains open.

Run `python3 outputs/COLLATZ_P53_GAP3_PRINCIPAL/verify.py` from the repository
to verify the transport manifest and import closure. It does not invoke Lean.
