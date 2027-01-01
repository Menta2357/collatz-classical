import CoberturaD2Row27

namespace CollatzCharacterBridge.CoberturaD2Composition

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open TerrasClock (orbit oddCount additive)

/-- A forward physical leg on the shortcut clock, with its exact book. -/
abbrev PhysicalBook (start terminal steps odds cost : Nat) : Prop :=
  orbit start steps = terminal ∧
    oddCount start steps = odds ∧ additive start steps = cost

/-- The two physical legs certify a common endpoint. P transports convergence
    from X to Y separately and contributes no physical time or additive. -/
theorem transport {n k a nSteps nOdds nCost ySteps yOdds yCost : Nat}
    (fromOrigin : PhysicalBook n a nSteps nOdds nCost)
    (fromY : PhysicalBook (Y (3*k+1)) a ySteps yOdds yCost)
    (restOne : ∀ i, Transfer (3*i+1))
    (atSource : Converges (X (3*k+1))) : Converges n := by
  have atMeeting := (converges_shift (Y (3*k+1)) ySteps).mpr (restOne k atSource)
  rw [fromY.1, ←fromOrigin.1] at atMeeting
  exact (converges_shift n nSteps).mp atMeeting

theorem exclude_minimal {n k a nSteps nOdds nCost ySteps yOdds yCost : Nat}
    (fromOrigin : PhysicalBook n a nSteps nOdds nCost)
    (fromY : PhysicalBook (Y (3*k+1)) a ySteps yOdds yCost)
    (restOne : ∀ i, Transfer (3*i+1))
    (positive : 0 < X (3*k+1)) (price : X (3*k+1) < n)
    (smaller : ∀ w, 0 < w → w < n → Converges w) : Converges n :=
  transport fromOrigin fromY restOne (smaller _ positive price)

/-- Consume the existing physical certificate for OOEO without rebuilding it. -/
theorem row27 (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (smaller : ∀ w, 0 < w → w < CoberturaD2Row27.origin h → Converges w) :
    Converges (CoberturaD2Row27.origin h) := by
  obtain ⟨positive, price⟩ := CoberturaD2Row27.endpoint_price h
  exact exclude_minimal (a := Y (CoberturaD2Row27.label h))
    (CoberturaD2Row27.physical_book h)
    (show PhysicalBook (Y (CoberturaD2Row27.label h)) _ 0 0 0 from ⟨rfl, rfl, rfl⟩)
    restOne positive price smaller

namespace Row75

def origin (h : Nat) : Nat := 75 + 20736*h
def index (h : Nat) : Nat := 5 + 1536*h
def meeting (h : Nat) : Nat := 113 + 31104*h

/-- nOeeP gives O from n and EE from Y to the same point. -/
theorem physical_books (h : Nat) :
    PhysicalBook (origin h) (meeting h) 1 1 1 ∧
    PhysicalBook (Y (3*index h+1)) (meeting h) 2 0 0 := by
  have originForm : origin h = 75 + 2^1*(10368*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have targetForm : Y (3*index h+1) = 452 + 2^2*(31104*h) := by
    simp only [Y, index, Nat.reducePow]
    omega
  obtain ⟨atLeft, leftOdds, leftCost⟩ := cylinder 75 1 (10368*h)
  obtain ⟨atRight, rightOdds, rightCost⟩ := cylinder 452 2 (31104*h)
  unfold PhysicalBook
  rw [originForm, targetForm]
  refine ⟨⟨?_, leftOdds.trans (by decide), leftCost.trans (by decide)⟩,
    ⟨?_, rightOdds.trans (by decide), rightCost.trans (by decide)⟩⟩
  · rw [atLeft, show orbit 75 1 = 113 by decide, show oddCount 75 1 = 1 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [atRight, show orbit 452 2 = 113 by decide, show oddCount 452 2 = 0 by decide]
    simp only [meeting, Nat.reducePow, Nat.one_mul]

theorem endpoint_price (h : Nat) : 0 < X (3*index h+1) ∧ X (3*index h+1) < origin h := by
  simp only [X, index, origin]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨fromOrigin, fromY⟩ := physical_books h
  obtain ⟨positive, price⟩ := endpoint_price h
  exact CoberturaD2Composition.exclude_minimal fromOrigin fromY restOne positive price smaller

end Row75
end CollatzCharacterBridge.CoberturaD2Composition
