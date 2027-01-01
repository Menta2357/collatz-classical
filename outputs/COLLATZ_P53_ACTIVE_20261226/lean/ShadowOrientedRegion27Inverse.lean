import ShadowOrientedRegion81Over2InverseLocalRows
namespace ShadowOrientedRegion27Inverse
open ShadowOrientedPrice43NarrowDual ShadowOrientedMinimum
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

theorem inverseFamily (t : Nat) :
    Converges (1+2*t) ↔ Converges (2+3*t) := by
  have E := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) t
  change orbit (1+2*t) 1=2+3*t at E
  have H := converges_shift (1+2*t) 1
  rw [E] at H
  exact H.symm

/-- An entire ternary class is reduced by the genuine odd predecessor.
No change to the minimum score or a new transfer assumption. -/
theorem region {o n : Nat} {rev : Bool} (LM : WMin o rev)
    (mod3 : n%3=2) (bound : 27*(n+1)≤score o rev) :
    Converges n := by
  let t:=n/3
  have N : n=2+3*t := by unfold t; omega
  have Q : 0<1+2*t := by omega
  have B : 81*(1+2*t+1)≤2*score o rev := by omega
  have C := ShadowOrientedRegion81Over2.region LM Q B
  rw [N]
  exact (inverseFamily t).mp C

end ShadowOrientedRegion27Inverse
