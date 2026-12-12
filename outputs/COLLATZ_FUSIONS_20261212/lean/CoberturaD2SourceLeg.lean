import CoberturaD2Composition

namespace CollatzCharacterBridge.CoberturaD2SourceLeg

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open CoberturaD2Composition (PhysicalBook transport)
open TerrasClock (orbit oddCount)

/-- Use minimality at the end of the source's physical leg, then transport
    convergence back to X before applying the logical transfer. -/
theorem exclude_minimal_after_source
    {n k a z nSteps nOdds nCost ySteps yOdds yCost xSteps xOdds xCost : Nat}
    (fromOrigin : PhysicalBook n a nSteps nOdds nCost)
    (fromY : PhysicalBook (Y (3*k+1)) a ySteps yOdds yCost)
    (fromX : PhysicalBook (X (3*k+1)) z xSteps xOdds xCost)
    (restOne : ∀ i, Transfer (3*i+1)) (positive : 0 < z) (price : z < n)
    (smaller : ∀ w, 0 < w → w < n → Converges w) : Converges n := by
  have atCut := smaller z positive price
  rw [←fromX.1] at atCut
  exact transport fromOrigin fromY restOne ((converges_shift (X (3*k+1)) xSteps).mp atCut)

namespace Row19

def origin (h : Nat) : Nat := 19 + 20736*h
def index (h : Nat) : Nat := 11 + 12288*h
def meeting (h : Nat) : Nat := 44 + 46656*h
def cut (h : Nat) : Nat := 13 + 13824*h

/-- In nOOeeeeoePEEE the left meeting is reached by OO from n and
    EOEEEE from Y. The right leg goes from X to the cut by EEE. -/
theorem physical_books (h : Nat) :
    PhysicalBook (origin h) (meeting h) 2 2 5 ∧
    PhysicalBook (Y (3*index h+1)) (meeting h) 6 1 2 ∧
    PhysicalBook (X (3*index h+1)) (cut h) 3 0 0 := by
  have originForm : origin h = 19 + 2^2*(5184*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have targetForm : Y (3*index h+1) = 938 + 2^6*(15552*h) := by
    simp only [Y, index, Nat.reducePow]
    omega
  have sourceForm : X (3*index h+1) = 104 + 2^3*(13824*h) := by
    simp only [X, index, Nat.reducePow]
    omega
  obtain ⟨nEnd, nOdds, nCost⟩ := cylinder 19 2 (5184*h)
  obtain ⟨yEnd, yOdds, yCost⟩ := cylinder 938 6 (15552*h)
  obtain ⟨xEnd, xOdds, xCost⟩ := cylinder 104 3 (13824*h)
  unfold PhysicalBook
  rw [originForm, targetForm, sourceForm]
  refine ⟨⟨?_, nOdds.trans (by decide), nCost.trans (by decide)⟩,
    ⟨?_, yOdds.trans (by decide), yCost.trans (by decide)⟩,
    ⟨?_, xOdds.trans (by decide), xCost.trans (by decide)⟩⟩
  · rw [nEnd, show orbit 19 2 = 44 by decide, show oddCount 19 2 = 2 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [yEnd, show orbit 938 6 = 44 by decide, show oddCount 938 6 = 1 by decide]
    simp only [meeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [xEnd, show orbit 104 3 = 13 by decide, show oddCount 104 3 = 0 by decide]
    simp only [cut, Nat.reducePow, Nat.one_mul]

theorem endpoint_price (h : Nat) :
    0 < cut h ∧ cut h < origin h ∧ origin h < X (3*index h+1) := by
  simp only [cut, origin, X, index]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨fromOrigin, fromY, fromX⟩ := physical_books h
  obtain ⟨positive, price, _⟩ := endpoint_price h
  exact exclude_minimal_after_source fromOrigin fromY fromX restOne positive price smaller

end Row19
end CollatzCharacterBridge.CoberturaD2SourceLeg
