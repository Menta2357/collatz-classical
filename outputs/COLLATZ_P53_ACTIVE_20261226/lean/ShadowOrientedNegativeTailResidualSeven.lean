import ShadowOrientedNegativeTail1FullF
import ShadowOrientedNegativeTail3AllR
import ShadowOrientedNegativeCycleRegionV2
import ShadowOrientedLexNarrowReverse
namespace ShadowOrientedNegativeTailResidualSeven
open ShadowOrientedPrice43NarrowDual ShadowOrientedRegionLexMinimum
set_option maxHeartbeats 1500000

theorem forward {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h) (cp : 0<c)
    (LM : WMin (2^h*c-r) false) :
    (r=1 ∨ r=2) ∧ (r=1 → c%27≠0 ∧ (2^(h-16)*c)%3≠1) := by
  have E:=ShadowOrientedNegativeTailResidual.forward rp rh hh cp LM
  refine ⟨?_,?_⟩
  · simpa [ShadowOrientedNegativeTailResidual.restF] using E
  · intro R
    subst r
    constructor
    · intro D
      exact ShadowOrientedNegativeTailOneF.exclude (by omega : 13≤h) cp D LM
    · intro G
      exact ShadowOrientedNegativeTail1FullF.exclude (by omega : 16≤h) G LM

theorem reverse {r h c : Nat} (rp : 0<r) (rh : r≤8192) (hh : 214≤h) (cp : 0<c)
    (LM : LMin (2^h*c-r) true) :
    (r=1 ∨ r=2 ∨ r=9 ∨ r=11 ∨ r=12) ∧
    (r=1 → c%729≠0) ∧ (r=2 → c%27≠0) ∧
    (r=12 → (2^(h-13)*c)%3≠1) ∧
    (2^h*c-r)%9≠6 := by
  have E := (ShadowOrientedNegativeTailResidual.reverse rp rh hh cp LM.1).1
  have A : r≠3 := by
    intro N; subst r
    exact ShadowOrientedNegativeTail3AllR.exclude (by omega : 19≤h) cp LM.1
  have B : r≠15 := by
    intro N; subst r
    exact ShadowOrientedNegativeTailFifteenR.exclude (by omega : 13≤h) cp LM.1
  have C : r≠31 := by
    intro N; subst r
    exact ShadowOrientedNegativeTail31AllRV2.exclude (by omega : 13≤h) cp LM.1
  simp [ShadowOrientedNegativeTailResidual.restR] at E
  refine ⟨by omega,?_,?_,?_,?_⟩
  · intro H D
    subst r
    exact ShadowOrientedNegativeCycleRegionV2.one (by omega : 13≤h) cp D LM.1
  · intro H D
    subst r
    exact ShadowOrientedNegativeCycleRegionV2.two (by omega : 13≤h) cp D LM.1
  · intro H G
    subst r
    exact ShadowOrientedNegativeTail12R.tail (by omega : 13≤h) G LM.1
  · intro N
    exact ShadowOrientedLexTiedAll.excludeResidue N LM
end ShadowOrientedNegativeTailResidualSeven
