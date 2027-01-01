import CoberturaD2FiniteChain

namespace CollatzCharacterBridge.CoberturaD2Row15

open CoberturaInverted (Converges Transfer cylinder)
open CoberturaD2Composition (PhysicalBook)
open CoberturaD2FiniteChain (Chain)
open TerrasClock (orbit oddCount)

def origin (h : Nat) : Nat := 15 + 20736*h
def predecessor (h : Nat) : Nat := origin h-1
def meeting (h : Nat) : Nat := 20 + 26244*h

theorem bridge_phase (h : Nat) :
    origin h+1 = 16*(1+1296*h) ∧
    (1+1296*h)%2 = 1 ∧ (81*(1+1296*h))%4 = 1 := by
  simp only [origin]
  omega

/-- OOOOEE from n and EOOOEO from n-1 meet at the same physical cut. -/
theorem bridge (h : Nat) :
    PhysicalBook (origin h) (meeting h) 6 4 65 ∧
    PhysicalBook (predecessor h) (meeting h) 6 4 146 := by
  have nForm : origin h = 15 + 2^6*(324*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have predForm : predecessor h = 14 + 2^6*(324*h) := by
    simp only [predecessor, origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
    omega
  obtain ⟨nEnd, nOdds, nCost⟩ := cylinder 15 6 (324*h)
  obtain ⟨pEnd, pOdds, pCost⟩ := cylinder 14 6 (324*h)
  unfold PhysicalBook
  rw [nForm, predForm]
  refine ⟨⟨?_, nOdds.trans (by decide), nCost.trans (by decide)⟩,
    ⟨?_, pOdds.trans (by decide), pCost.trans (by decide)⟩⟩
  · rw [nEnd, show orbit 15 6 = 20 by decide, show oddCount 15 6 = 4 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [pEnd, show orbit 14 6 = 20 by decide, show oddCount 14 6 = 4 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]

theorem chain (h : Nat) : Chain (origin h) (predecessor h) := by
  obtain ⟨fromN, fromPred⟩ := bridge h
  exact .physical fromN fromPred (.done (predecessor h))

theorem endpoint_price (h : Nat) : 0 < predecessor h ∧ predecessor h < origin h := by
  simp only [predecessor, origin]
  omega

/-- The common D2 interface keeps the rest-one premise. This particular
    chain consists of a physical meeting and consumes no P move. -/
theorem exclude_minimal (h : Nat) (restOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨positive, price⟩ := endpoint_price h
  exact (chain h).exclude_minimal restOne positive price smaller

end CollatzCharacterBridge.CoberturaD2Row15
