import CoberturaD2Composition

namespace CollatzCharacterBridge.CoberturaD2Row379

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open CoberturaD2Composition (PhysicalBook)
open TerrasClock (orbit oddCount)

def origin (h : Nat) : Nat := 379 + 20736*h
def firstIndex (h : Nat) : Nat := 449 + 24576*h
def secondIndex (h : Nat) : Nat := 35 + 1944*h
def meeting (h : Nat) : Nat := 569 + 31104*h

/-- Physical legs of nOeeeeeePEOOOEOOOEEP. Neither P enters a book. -/
theorem physical_books (h : Nat) :
    PhysicalBook (origin h) (meeting h) 1 1 1 ∧
    PhysicalBook (Y (3*firstIndex h+1)) (meeting h) 6 0 0 ∧
    PhysicalBook (X (3*firstIndex h+1)) (Y (3*secondIndex h+1)) 10 6 1634 := by
  have originForm : origin h = 379 + 2^1*(10368*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have firstTargetForm : Y (3*firstIndex h+1) = 36416 + 2^6*(31104*h) := by
    simp only [Y, firstIndex, Nat.reducePow]
    omega
  have firstSourceForm : X (3*firstIndex h+1) = 4046 + 2^10*(216*h) := by
    simp only [X, firstIndex, Nat.reducePow]
    omega
  obtain ⟨nEnd, nOdds, nCost⟩ := cylinder 379 1 (10368*h)
  obtain ⟨yEnd, yOdds, yCost⟩ := cylinder 36416 6 (31104*h)
  obtain ⟨xEnd, xOdds, xCost⟩ := cylinder 4046 10 (216*h)
  unfold PhysicalBook
  rw [originForm, firstTargetForm, firstSourceForm]
  refine ⟨⟨?_, nOdds.trans (by decide), nCost.trans (by decide)⟩,
    ⟨?_, yOdds.trans (by decide), yCost.trans (by decide)⟩,
    ⟨?_, xOdds.trans (by decide), xCost.trans (by decide)⟩⟩
  · rw [nEnd, show orbit 379 1 = 569 by decide, show oddCount 379 1 = 1 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [yEnd, show orbit 36416 6 = 569 by decide, show oddCount 36416 6 = 0 by decide]
    simp only [meeting, Nat.reducePow, Nat.one_mul]
  · rw [xEnd, show orbit 4046 10 = 2882 by decide, show oddCount 4046 10 = 6 by decide]
    simp only [Y, secondIndex, Nat.reducePow]
    omega

/-- Starting with C(X₂), the second P gives C(Y₂), the physical leg
    gives C(X₁), and the first P and left meeting give C(n). -/
theorem transport (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (atSecondSource : Converges (X (3*secondIndex h+1))) : Converges (origin h) := by
  obtain ⟨fromOrigin, fromFirstY, between⟩ := physical_books h
  have atSecondTarget := restOne (secondIndex h) atSecondSource
  rw [←between.1] at atSecondTarget
  have atFirstSource := (converges_shift (X (3*firstIndex h+1)) 10).mp atSecondTarget
  exact CoberturaD2Composition.transport fromOrigin fromFirstY restOne atFirstSource

theorem endpoint_price (h : Nat) :
    0 < X (3*secondIndex h+1) ∧ X (3*secondIndex h+1) < origin h := by
  simp only [origin, X, secondIndex]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨positive, price⟩ := endpoint_price h
  exact transport h restOne (smaller _ positive price)

end CollatzCharacterBridge.CoberturaD2Row379
