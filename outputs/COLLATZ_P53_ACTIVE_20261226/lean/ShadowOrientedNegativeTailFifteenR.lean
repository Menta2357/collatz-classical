import ShadowOrientedNegativeTailOneF
namespace ShadowOrientedNegativeTailFifteenR
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (8177+8192*t) true := by
  intro LM
  let a:=8177+8192*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 68*(575+576*t+1)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a X; omega
  have C:=ShadowOrientedRegion68V2.region LM (n:=575+576*t) (by omega) B
  have M:=meet_sound ⟨24533,24576⟩ 7 ⟨575,576⟩ 0 (by decide +kernel) t
  change orbit (24533+24576*t) 7=575+576*t at M
  have E0 : X a=24533+24576*t := by unfold X a; omega
  rw [←E0] at M
  exact LM.1.2 ((converges_shift (X a) 7).mp (M.symm ▸ C))

theorem exclude {h c : Nat} (hh : 13≤h) (hc : 0<c) :
    ¬WMin (2^h*c-15) true := by
  let w:=2^(h-13)*c
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  have D : 2^h*c=8192*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 8192*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
  rw [D,show 8192*w-15=8177+8192*(w-1) by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeTailFifteenR
