import ShadowOrientedNegativeSeed214Complete
import ShadowOrientedNegativeException3
namespace ShadowOrientedNegativeTailResidual
open ShadowOrientedNegativeSeed214 ShadowOrientedPrice43NarrowDual
open ShadowOrientedNegativeCycleTailScoreV2
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

def restF : List Nat := [1,2]
def restR : List Nat := [1,2,3,9,11,12,15,31]

def atlas (r : Nat) (rev : Bool) : Bool :=
  ShadowOrientedPrice43DiscountAtlasV2.atlasCovered (8192-r) rev

theorem tableF : badF.all (fun r => decide (r∈restF) || atlas r false)=true := by decide +kernel
theorem tableR : badR.all (fun r => decide (r∈restR ∨ r=23) || atlas r true)=true := by decide +kernel

theorem noAtlas {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h)
    (cp : 0<c) {rev : Bool} (LM : WMin (2^h*c-r) rev) : atlas r rev=false := by
  have E := negativeResidue rp rh (by omega : 13≤h) cp
  have P := ShadowOrientedPrice43DiscountAtlasV2.periodic (2^h*c-r) rev
  rw [E] at P
  unfold atlas
  cases V : ShadowOrientedPrice43DiscountAtlasV2.atlasCovered (8192-r) rev
  · rfl
  · exact False.elim (retain (P.symm.trans V) LM)

theorem forward {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h)
    (cp : 0<c) (LM : WMin (2^h*c-r) false) : r∈restF := by
  have B : r∈badF := by
    apply Classical.byContradiction
    intro N
    exact ShadowOrientedNegativeSeed214Complete.exclude rp rh hh cp false N LM
  have T:=List.all_eq_true.mp tableF r B
  rw [noAtlas rp rh hh cp LM,Bool.or_false,decide_eq_true_eq] at T
  exact T

theorem reverse {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h)
    (cp : 0<c) (LM : WMin (2^h*c-r) true) :
    r∈restR ∧ (r=3 → (2^(h-13)*c)%3≠1) := by
  have B : r∈badR := by
    apply Classical.byContradiction
    intro N
    exact ShadowOrientedNegativeSeed214Complete.exclude rp rh hh cp true N LM
  have T:=List.all_eq_true.mp tableR r B
  rw [noAtlas rp rh hh cp LM,Bool.or_false,decide_eq_true_eq] at T
  refine ⟨?_,?_⟩
  · rcases T with R|R
    · exact R
    · subst r
      exact False.elim (ShadowOrientedNegativeException23.exclude (by omega : 24≤h) cp LM)
  · intro E G
    subst r
    exact ShadowOrientedNegativeException3.exclude (by omega : 13≤h) G LM

end ShadowOrientedNegativeTailResidual
