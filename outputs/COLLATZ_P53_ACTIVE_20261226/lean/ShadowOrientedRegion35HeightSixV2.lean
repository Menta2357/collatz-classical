import ShadowOrientedRegion32FirstReturnObstruction
namespace ShadowOrientedRegion35HeightSixV2
open ShadowOrientedPrice43NarrowDual ShadowOrientedMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

theorem low (t : Nat) {o : Nat} {r : Bool} (LM : WMin o r)
    (bound : 35*(63+256*t+1)≤score o r)
    (earlier : ∀ n<63+256*t, 0<n → Converges n) : Converges (63+256*t) := by
  let j := 6+27*t
  have C : Converges (X j) := earlier _ (by unfold X j; omega) (by unfold X j; omega)
  have U := upper j false
  change score j false≤4*Y j at U
  have lt : score j false<score o r := by unfold j; unfold Y j at U; omega
  have CY := payF LM lt C
  have E := meet_sound ⟨63,256⟩ 8 ⟨182,729⟩ 0 (by decide +kernel) t
  change orbit (63+256*t) 8=182+729*t at E
  have F : Y j=182+729*t := by unfold Y j; omega
  rw [F,←E] at CY
  exact (converges_shift (63+256*t) 8).mp CY

theorem high (t : Nat) {o : Nat} {r : Bool} (LM : WMin o r)
    (bound : 35*(191+256*t+1)≤score o r)
    (earlier : ∀ n<191+256*t, 0<n → Converges n) : Converges (191+256*t) := by
  let j := 60+81*t
  have C : Converges (X j) := earlier _ (by unfold X j; omega) (by unfold X j; omega)
  have U := upper j false
  change score j false≤4*Y j at U
  have lt : score j false<score o r := by unfold j; unfold Y j at U; omega
  have CY := payF LM lt C
  have E := meet_sound ⟨191,256⟩ 8 ⟨1640,2187⟩ 0 (by decide +kernel) t
  change orbit (191+256*t) 8=1640+2187*t at E
  have F : Y j=1640+2187*t := by unfold Y j; omega
  rw [F,←E] at CY
  exact (converges_shift (191+256*t) 8).mp CY

/-- All exact height-six odd runs, with no case restriction beyond odd v,
are excluded as least positive counterexamples at budget35. -/
theorem allH6 {v o : Nat} {r : Bool} (LM : WMin o r) (odd : v%2=1)
    (bound : 35*(64*v)≤score o r)
    (earlier : ∀ n<64*v-1, 0<n → Converges n) :
    Converges (64*v-1) := by
  by_cases A : v%4=1
  · have E : v=1+4*(v/4) := by omega
    have M : 64*v-1=63+256*(v/4) := by omega
    rw [M] at earlier ⊢
    exact low (v/4) LM (by omega) earlier
  · have E : v=3+4*(v/4) := by omega
    have M : 64*v-1=191+256*(v/4) := by omega
    rw [M] at earlier ⊢
    exact high (v/4) LM (by omega) earlier
end ShadowOrientedRegion35HeightSixV2
