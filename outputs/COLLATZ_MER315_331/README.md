# MER315–331: synchronous meetings for the shortcut Collatz map

The map used here is T(n) = n/2 for even n and (3n+1)/2 for odd n.
Two orbits meet synchronously when T^k(x) = T^k(y) for the **same**
nonnegative k. The clock may depend on the input.

## What the Lean statements establish

- [Mer324.goodDensity](Mer324.lean): the proportion of indices i in [0,N)
  for which 3i+2 and 27i+20 meet synchronously tends to one.
- [Mer325.originalBanach and neighborsBanach](Mer325.lean): the fraction
  that never meet tends to zero uniformly over starting positions of
  intervals of length N, for the original pair and for n and n+j with
  each **fixed** j. This is not a bound uniform in j.
- [Mer329.directedBlock](Mer329.lean): given a positive target not divisible
  by 3, a length J+1 and a lower bound A, there are n>A and t such that
  all n through n+J reach that target at t. In particular this holds for 1.
- [Mer329.hitsGapsIff](Mer329.lean): bounded gaps between positive inputs
  that reach 1 are equivalent to universal convergence on positive inputs.
- [Mer330](Mer330.lean) and [Mer331](Mer331.lean) give criteria for density-one
  convergence. The required coverage or moment hypotheses are **not proved**.

**Open:** neither universal convergence nor density-one convergence to 1
follows here. A shared orbit need not be known to reach 1. No claim of
priority is made. This package does not change the main theorem or active
residual of the repository.

## Reproduce

Use the repository's Lean 4.21.0 toolchain and pinned Mathlib dependencies.
With those dependencies built, run this Bash snippet from the checkout root.
It writes compiled artifacts to a fresh temporary directory.

```bash
set -euo pipefail
src="$PWD/outputs/COLLATZ_MER315_331"
out="$(mktemp -d)"
(cd "$src" && shasum -a 256 -c SHA256SUMS)
cp "$src"/*.lean "$out/"
cp outputs/COLLATZ_FUSIONS_20261212/lean/TerrasClock.lean "$out/"
deps="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out"
IFS=: read -r -a paths <<< "$deps"
for path in "${paths[@]}"; do
  case "$path" in
    /*) LEAN_PATH="$LEAN_PATH:$path" ;;
    *)  LEAN_PATH="$LEAN_PATH:$PWD/$path" ;;
  esac
done
lean_bin="$(lake env which lean)"
cd "$out"
"$lean_bin" -j1 -o TerrasClock.olean TerrasClock.lean
for n in {315..331}; do
  "$lean_bin" -j1 -s65536 -DwarningAsError=true -DElab.async=false -o "Mer$n.olean" "Mer$n.lean"
  "$lean_bin" -j1 -s65536 -DwarningAsError=true -DElab.async=false "Audit$n.lean"
done
```

The audit modules import the compiled results and print their statements
or axiom dependencies. RECIBOS.json records the source hashes and local
verification summaries; SHA256SUMS covers the distributed files except itself.
