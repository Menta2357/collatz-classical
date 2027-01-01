import CoberturaD2FiniteChain

namespace CollatzCharacterBridge.CoberturaD2Row231

open CoberturaInverted (X Y Converges Transfer cylinder)
open CoberturaD2Composition (PhysicalBook)
open CoberturaD2FiniteChain (Chain)
open TerrasClock (orbit oddCount)

def origin (h : Nat) : Nat := 231 + 20736*h
def alternate (h : Nat) : Nat := 2*origin h+1
def meeting (h : Nat) : Nat := 587 + 52488*h
def index (h : Nat) : Nat := 8 + 768*h

theorem bridge_phase (h : Nat) :
    origin h+1 = 8*(29+2592*h) ∧
    (29+2592*h)%2 = 1 ∧ (27*(29+2592*h))%4 = 3 := by
  simp only [origin]
  omega

/-- From the original n, OOOEO reaches the same cut as OOOOEE from M. -/
theorem bridge (h : Nat) :
    PhysicalBook (origin h) (meeting h) 5 4 73 ∧
    PhysicalBook (alternate h) (meeting h) 6 4 65 := by
  have nForm : origin h = 231 + 2^5*(648*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have mForm : alternate h = 463 + 2^6*(648*h) := by
    simp only [alternate, origin, Nat.reducePow]
    omega
  obtain ⟨nEnd, nOdds, nCost⟩ := cylinder 231 5 (648*h)
  obtain ⟨mEnd, mOdds, mCost⟩ := cylinder 463 6 (648*h)
  unfold PhysicalBook
  rw [nForm, mForm]
  refine ⟨⟨?_, nOdds.trans (by decide), nCost.trans (by decide)⟩,
    ⟨?_, mOdds.trans (by decide), mCost.trans (by decide)⟩⟩
  · rw [nEnd, show orbit 231 5 = 587 by decide, show oddCount 231 5 = 4 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [mEnd, show orbit 463 6 = 587 by decide, show oddCount 463 6 = 4 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]

/-- The O in MOP is physical. The remaining P will be used logically. -/
theorem alternate_leg (h : Nat) :
    PhysicalBook (alternate h) (Y (3*index h+1)) 1 1 1 := by
  have mForm : alternate h = 463 + 2^1*(20736*h) := by
    simp only [alternate, origin, Nat.reducePow]
    omega
  obtain ⟨mEnd, mOdds, mCost⟩ := cylinder 463 1 (20736*h)
  unfold PhysicalBook
  rw [mForm]
  refine ⟨?_, mOdds.trans (by decide), mCost.trans (by decide)⟩
  rw [mEnd, show orbit 463 1 = 695 by decide, show oddCount 463 1 = 1 by decide]
  simp only [Y, index, Nat.reducePow]
  omega

theorem chain (h : Nat) : Chain (origin h) (X (3*index h+1)) := by
  obtain ⟨fromN, fromM⟩ := bridge h
  have atY : PhysicalBook (Y (3*index h+1)) (Y (3*index h+1)) 0 0 0 := ⟨rfl, rfl, rfl⟩
  exact .physical fromN fromM
    (.physical (alternate_leg h) atY (.transfer (index h) (.done (X (3*index h+1)))))

theorem endpoint_price (h : Nat) : 0 < X (3*index h+1) ∧ X (3*index h+1) < origin h := by
  simp only [origin, index, X]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨positive, price⟩ := endpoint_price h
  exact (chain h).exclude_minimal restOne positive price smaller

end CollatzCharacterBridge.CoberturaD2Row231
