import ShadowTernaryNoSmallerPredecessorV2
namespace ShadowOrientedRegionCheapY
open ShadowOrientedPrice43NarrowDual ShadowOrientedMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem paidY {o j : Nat} {rev : Bool} (LM : WMin o rev)
    (lt : score j false < score o rev)
    (bound : 27*(X j+1)≤score o rev) : Converges (Y j) := by
  have HX : X j % 3=2 := by unfold X; omega
  exact payF LM lt (ShadowOrientedRegion27Inverse.region LM HX bound)

theorem cheapY {o j : Nat} {rev : Bool} (LM : WMin o rev)
    (bound : 4*Y j<score o rev) : Converges (Y j) := by
  by_cases h : j=0
  · subst j
    exact ⟨6, by decide +kernel⟩
  have U := upper j false
  change score j false≤4*Y j at U
  have LT := Nat.lt_of_le_of_lt U bound
  have P : 27*(X j+1)≤score o rev := by
    unfold X Y at *
    omega
  exact paidY LM LT P

/-- Sufficient local terminal condition on the whole residue class 20 mod 27. -/
theorem cheapResidue {o n : Nat} {rev : Bool} (LM : WMin o rev)
    (res : n%27=20) (bound : 4*n<score o rev) : Converges n := by
  let j:=n/27
  have E : n=Y j := by unfold j Y; omega
  rw [E] at bound ⊢
  exact cheapY LM bound

end ShadowOrientedRegionCheapY
