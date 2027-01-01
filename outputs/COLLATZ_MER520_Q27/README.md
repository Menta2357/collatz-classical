# MER520 and Q27 certified sources

Entry points in this release: Mer520, Q27WindowDefects. Auxiliary results with their stated guards and hypotheses. Dependency sources needed for reproduction are included. Their inclusion does not change the active residual or assert a universal or Almost-All result.

Use Lean 4.21.0 with the repository-pinned Mathlib and previously published modules on LEAN_PATH. Compile lean/ following the order in receipts.json, then independently reimport the matching audit files. SHA256SUMS covers the package.

Mer520.progression gives a progression at each clock s ≥ 18, with an exact X contact and a lower source B for sufficiently large parameters. It is an implication from Transfer(B) to Transfer(A).

Q27WindowDefects.windowDefects establishes descent and both first-window defects on the same witnesses under its explicit size guards. The joint removal of both branches remains open.
