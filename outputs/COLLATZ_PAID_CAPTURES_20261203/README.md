# Paid captures in Q67, Front4b, and B

We use the accelerated odd-to-odd Collatz map $T$. A physical segment with book $(j,S,B)$ ends at $X=T^j(N)$ and satisfies $2^S X=3^jN+B$. The source of a capture has a separate physical segment and its own book. If the source is positive, odd, and strictly smaller than $N$, convergence transfers from it to $N$. The corresponding inductive conclusion excludes $N$ as a least nonconvergent odd seed.

## Q67, return 55

For every $t\ge0$, the seed $N=147689623404908334263291007+2^{88}t$ reaches $Z=166498133735738636077832537+2\cdot3^{55}t$ on return 55. The source $w=(2Z-1)/3$ reaches $Z$ in one return with valuation 1. The proof lifts the physical 54-return prefix, then uses the shared quarter-source consumer for the final valuation 3. The original book is $(55,87,1044280245944710194722278987)$, and the source book is $(1,1,1)$. [Lean Q67 certificate](lean/Q67T55Capture.lean)

## Front4b, the valuation-5 continuation of $(1,1,2)$

Let $Q$ be the actual endpoint of $(1,1,2)$ from $V$, and let $Y$ be its actual next odd state with valuation 5. Then $16Q=27V+19$ and $32Y=3Q+1$. The R78 construction $w=(Q-13)/24$ gives the physical path $(1,1)$ to the same $Y$. The strict price is $Q<24N+13$. The proof instantiates R78's arithmetic in the Front4b physical segment kernel and retains the original history into $Q$.

The guard holds throughout the historical progression $u=1622008461670733919690+2^{46}3^{17}t$ for the seed map in the certificate. The books to $Y$ are $(73,115,333655026060855151695277554770985739)$ from $N$ and $(2,2,5)$ from $w$. [Lean Front4b certificate](lean/Front4bR78.lean)

## B, second valuation 2

The physical histories \((1,1,1,2,2)\) and \((1^{98},55,4)\) meet at the same terminal for every nonnegative parameter in the certified affine family. Original and source books are \((5,7,227)\) and \((100,157,526795502273659008183451517178873131548114686929)\). The original seed increases by \(2^8 3^{95}\) per parameter, while the source increases by \(2^{158}\). The strict source price is preserved at every parameter. [Lean B certificate](lean/BSecondTwoCapture.lean)

## General source construction by binary truncation

For a physical suffix \(X\to Y\) of \(k\) odd returns and \(S\) divisions, assume \(Y\) is odd and \(3^k\mid Y+1\). Lean constructs the positive odd source \(w=\lfloor X/2^{S-k}\rfloor\) and its physical \(k\)-one path to \(Y\). The source book is \((k,k,3^k-2^k)\). If the existing history starts at \(N\) and reaches \(X\), the exact price test is \(X<2^{S-k}N\). The historical segment composes with the suffix and the source keeps its own book. [Lean truncation and history consumer](lean/CogenticTruncation.lean)

### Agreement at the Front4b terminal

Let \(P\) be the state after the first two 1s of \((1,1,2,5)\). Its suffix \((2,5)\) uses seven divisions in two returns. The certified R78 phase gives \(9\mid Y+1\). Since \(4Q=3P+1\) and \(Q=24w+13\), one has \(P=32w+17\). Cogentic therefore selects the same \(w=\lfloor P/32\rfloor\), with its price still measured against the original \(N\).

The adjacent continuation \((1,1,2,2)\) has \(R\equiv10\bmod81\), which closes this truncation at \(R\). The high branch \(R\ge2N+1\) excludes sources of depth at most four at that terminal. A later exit may still pay. [Audited paper calculation](paper/VALUATION_TWO.md)

The secondary Cogentic construction yields a distinct mixed source for the high-valuation family under a double ternary reserve. Its exact price and physical book are verified on paper. [Double reserve calculation](paper/DOUBLE_RESERVE.md)

## Continuation certificates

- Front4b after the second 2. At the real next valuation e congruent to 5 modulo 6, the Cogentic source pays exactly under the stated price condition. This unit also gives the one-return source on odd e and the conditional A2 landing. [Lean](lean/Front4bValuationTwo.lean)
- Front4b witness. One physical seed reaches the shared state at return 80. The secondary source takes two returns, and Lean proves that every physical one-return source is above the same initial seed. [Lean](lean/Front4bValuationTwoWitness.lean)
- General double reserve. The secondary source follows a run of ones and then (2,1,2). The certificate supplies the exact auxiliary book, price, and a physical adapter for the high-valuation family. [Lean](lean/CogenticDoubleReserve.lean)
- B, finite prime support. Paper obstruction to an infinite sequence of distinct cuts with bounded macro lengths and a fixed finite set of cofactor primes. [Calculation](paper/B_PRIME_SUPPORT.md)
- Moderate secondary reserve. Lean proves the general interval implication for the physical word of sixteen ones followed by 5 and 7, and verifies a full affine family with a paid secondary source and the primary source above the original seed. [General Lean consumer](lean/CogenticModerate57.lean) · [Lean family](lean/CogenticModerate57Family.lean)
- Adaptive coverage exclusion. An independent proof exhausts the 16 pairs below the four cutoffs under the budget of at most J+3 odd source returns. It classifies all 37 retained shadow states using exact integer arithmetic. [Proof and verifier](paper/COVERAGE_NEGATIVE/RESULTADO.md)
- Adaptive coverage, sharp return ceiling. The 16 negative pairs admit no smaller source up to J+9 odd returns with arbitrary binary clock. One funded source in the case (4,5) reaches the same terminal in J+10, making the uniform ceiling sharp. [Proof and verifier](paper/COVERAGE_SIX/RESULTADO.md)

## Priority certificates

- Front4b contracting banks. A bank with at least three twos or a last valuation of at least two lowers the high checkpoint. With explicit closure under physical readmission, strong induction reaches the A2 window with the original book. [Lean](lean/Front4bContractingBank.lean)
- Front4b after three expansions. The family with the word (2,1,1) repeated three times and a final 7 pays through a two-return source even above the A2 window. An alternative first exit after two longer expansions lowers the state while staying above that window. [Lean family](lean/Front4bExpansiveExitSeven.lean) · [Paper classification](paper/FRONT4B_EXPANSIVE_BANKS.md)
- Cogentic first readmissions. Two physical reentries preserve eight exact binary and ternary valuations while the second height and the historical shortfall increase. The formal certificate proves the reentry adjacencies, heights and profiles for all parameters. The full chronology and short-source exclusion are proved on paper. [Lean](lean/CogenticProfileRecurrence.lean) · [Paper](paper/COGENTIC_EIGHT_RESERVES.md)
- B first new prime. Lean checks the coprime cofactor renewal and descent for three of the four parameter classes modulo four. The remaining class is t congruent to 1 modulo 4. [Lean](lean/BFirstNewPrime.lean)

## Front4b readmissions after the high valuation-three exit

A shared physical history supports separate Lean-certified affine families. An earlier valuation-six rupture reaches A2. A valuation-two rupture can remain above eight times the original seed, then reach B8 through the exact continuation (2,3,3). On the entire wider valuation-two cylinder the cut Z satisfies 23N < Z < 24N, with its same absolute ledger. A subsequent valuation five can pay through R78 above the A2 window. Valuation four enters an even-phase recursion that reaches A2 or B8 with a later clock, and the same consumer handles (3,2,2). Together with the certified short tails and the B8 entry via (2,3,3), the guards cover 57 of the 256 residue classes of the affine parameter. [Exact budgets and classification](paper/FRONT4B_AFTER_EXPANSIVE_THREE.md)

## Reproduction and scope

With Python 3 and the Lean 4.21.0 toolchain installed through elan, run `python3 -B scripts/verify.py`. [Clean rebuild log](provenance/clean_rebuild.log) The verifier checks the source hashes, rebuilds the exact import closure with one thread in a clean temporary directory, and imports the rebuilt modules to audit the declared axiom sets. [Source manifest](provenance/manifest.json) · [Local certificate fingerprints](provenance/source_receipts.json) · [Expected axiom sets](provenance/axioms_expected.json)

The certificates cover the stated progressions and the Front4b consumer covers its stated hypotheses. Coverage of the remaining valuations, high exits failing the price, and universal activation of a paid capture, descent, or decreasing-rank reentry remain open.
