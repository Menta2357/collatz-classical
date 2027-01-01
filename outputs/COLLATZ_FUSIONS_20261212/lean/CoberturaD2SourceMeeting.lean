import CoberturaD2SourceLeg

namespace CollatzCharacterBridge.CoberturaD2SourceMeeting

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open CoberturaD2Composition (PhysicalBook transport)
open TerrasClock (orbit oddCount)

/-- Minimality at z reaches X through a common future, then the separate
    transfer hypothesis reaches Y. Each physical leg keeps its own book. -/
theorem exclude_minimal_at_source_meeting
    {n k a b z nSteps nOdds nCost ySteps yOdds yCost xSteps xOdds xCost
      zSteps zOdds zCost : Nat}
    (fromOrigin : PhysicalBook n a nSteps nOdds nCost)
    (fromY : PhysicalBook (Y (3*k+1)) a ySteps yOdds yCost)
    (fromX : PhysicalBook (X (3*k+1)) b xSteps xOdds xCost)
    (fromZ : PhysicalBook z b zSteps zOdds zCost)
    (restOne : ∀ i, Transfer (3*i+1)) (positive : 0 < z) (price : z < n)
    (smaller : ∀ w, 0 < w → w < n → Converges w) : Converges n := by
  have atMeeting := (converges_shift z zSteps).mpr (smaller z positive price)
  rw [fromZ.1, ←fromX.1] at atMeeting
  exact transport fromOrigin fromY restOne ((converges_shift (X (3*k+1)) xSteps).mp atMeeting)

namespace Row615

def origin (h : Nat) : Nat := 615 + 20736*h
def index (h : Nat) : Nat := 1094 + 36864*h
def leftMeeting (h : Nat) : Nat := 2078 + 69984*h
def sourceMeeting (h : Nat) : Nat := 1169 + 39366*h
def cheaper (h : Nat) : Nat := 519 + 17496*h

/-- For nOOOeeeeeeoPOOEOOEOEEEEoo, the forward legs are OOO and
    OEEEEEE to the left meeting, and OOEOOEOEEEE and OO to the source meeting. -/
theorem physical_books (h : Nat) :
    PhysicalBook (origin h) (leftMeeting h) 3 3 19 ∧
    PhysicalBook (Y (3*index h+1)) (leftMeeting h) 7 1 1 ∧
    PhysicalBook (X (3*index h+1)) (sourceMeeting h) 11 5 319 ∧
    PhysicalBook (cheaper h) (sourceMeeting h) 2 2 5 := by
  have originForm : origin h = 615 + 2^3*(2592*h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  have targetForm : Y (3*index h+1) = 88661 + 2^7*(23328*h) := by
    simp only [Y, index, Nat.reducePow]
    omega
  have sourceForm : X (3*index h+1) = 9851 + 2^11*(162*h) := by
    simp only [X, index, Nat.reducePow]
    omega
  have cheaperForm : cheaper h = 519 + 2^2*(4374*h) := by
    simp only [cheaper, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  obtain ⟨nEnd, nOdds, nCost⟩ := cylinder 615 3 (2592*h)
  obtain ⟨yEnd, yOdds, yCost⟩ := cylinder 88661 7 (23328*h)
  obtain ⟨xEnd, xOdds, xCost⟩ := cylinder 9851 11 (162*h)
  obtain ⟨zEnd, zOdds, zCost⟩ := cylinder 519 2 (4374*h)
  unfold PhysicalBook
  rw [originForm, targetForm, sourceForm, cheaperForm]
  refine ⟨⟨?_, nOdds.trans (by decide), nCost.trans (by decide)⟩,
    ⟨?_, yOdds.trans (by decide), yCost.trans (by decide)⟩,
    ⟨?_, xOdds.trans (by decide), xCost.trans (by decide)⟩,
    ⟨?_, zOdds.trans (by decide), zCost.trans (by decide)⟩⟩
  · rw [nEnd, show orbit 615 3 = 2078 by decide, show oddCount 615 3 = 3 by decide]
    simp only [leftMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [yEnd, show orbit 88661 7 = 2078 by decide, show oddCount 88661 7 = 1 by decide]
    simp only [leftMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [xEnd, show orbit 9851 11 = 1169 by decide, show oddCount 9851 11 = 5 by decide]
    simp only [sourceMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]
  · rw [zEnd, show orbit 519 2 = 1169 by decide, show oddCount 519 2 = 2 by decide]
    simp only [sourceMeeting, Nat.reducePow, ←Nat.mul_assoc, Nat.reduceMul]

theorem endpoint_price (h : Nat) :
    0 < cheaper h ∧ cheaper h < origin h ∧ origin h < X (3*index h+1) := by
  simp only [cheaper, origin, X, index]
  omega

theorem exclude_minimal (h : Nat) (restOne : ∀ i, Transfer (3*i+1))
    (smaller : ∀ w, 0 < w → w < origin h → Converges w) : Converges (origin h) := by
  obtain ⟨fromOrigin, fromY, fromX, fromZ⟩ := physical_books h
  obtain ⟨positive, price, _⟩ := endpoint_price h
  exact exclude_minimal_at_source_meeting fromOrigin fromY fromX fromZ restOne positive price smaller

end Row615
end CollatzCharacterBridge.CoberturaD2SourceMeeting
