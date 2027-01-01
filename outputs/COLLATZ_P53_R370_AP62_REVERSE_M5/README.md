# R370 Y58 AP62 and Reverse M5

This package contains two active reductions on top of ReserveShiftedSeed. Both have height 1 and terminal m = 5.

- AP62: r = 386 + (2^155 · 3^134)n, with fresh witness 12536673097461016820733.
- Reverse M5: r = 6274 + (2^155 · 3^134)n, with fresh witness 186515986907148046040061 and disjunction from AP62.

The rank remains 523 and Remaining0 is open. Auxiliary Lean modules, where present, provide dependencies or supporting equivalences and add no active cut. M2 adaptive, g30, negative center, Long band, UnitEarlyFamily and the 426-prefix result are outside this release.

The archived AP62 build-input seal for NexoTernaryHeightX remains unavailable. The new isolated reconstruction used Lean 4.21.0 and produced byte-identical objects for NexoTernaryHeightX, AP62 and Reverse M5. Both independent reimports passed with standard axioms. The published package contains sources and audit evidence. The objects are identified by their hashes in the receipt.

Run python3 verify.py in a checkout with the preceding packages to check source hashes, import availability, audit hashes and the active receipt chain without building Lean.
