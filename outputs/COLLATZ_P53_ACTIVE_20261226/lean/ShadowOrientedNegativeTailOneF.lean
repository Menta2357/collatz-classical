import ShadowOrientedNegativeTailResidual
import ShadowOrientedRegion68V2
namespace ShadowOrientedNegativeTailOneF
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000

/-- A new parent-to-child cut at 24/27 of Y. Both discounted scores
remain intact, and the child X comes from the certified region. -/
theorem excludeBase (t : Nat) : ¬WMin (221183+221184*t) false := by
  intro LM
  let a := 221183+221184*t
  let j := 196607+196608*t
  change WMin a false at LM
  have H1 : a%8192=8191 ∧ a%3≠0 := by unfold a; omega
  have H2 : j%8192=8191 ∧ j%3≠0 := by unfold j; omega
  have S1 : ShadowOrientedPrice43NarrowDual.score a false=3*Y a := by
    simp [ShadowOrientedPrice43NarrowDual.score,H1]
  have S2 : ShadowOrientedPrice43NarrowDual.score j false=3*Y j := by
    simp [ShadowOrientedPrice43NarrowDual.score,H2]
  have P : ShadowOrientedPrice43NarrowDual.score j false<ShadowOrientedPrice43NarrowDual.score a false := by
    rw [S1,S2]; unfold a j Y; omega
  have R : 68*(262143+262144*t+1)≤ShadowOrientedPrice43NarrowDual.score a false := by
    rw [S1]; unfold a Y; omega
  have C:=ShadowOrientedRegion68V2.region LM (n:=262143+262144*t) (by omega) R
  have MX:=meet_sound ⟨262143,262144⟩ 2 ⟨589823,589824⟩ 0 (by decide +kernel) t
  change orbit (262143+262144*t) 2=589823+589824*t at MX
  have XJ : X j=589823+589824*t := by unfold X j; omega
  have CJ:Converges (X j) := by
    have H := (converges_shift (262143+262144*t) 2).mpr C
    rw [MX,←XJ] at H
    exact H
  have CY:=payF LM P CJ
  have MY:=meet_sound ⟨5308409,5308416⟩ 3 ⟨5971961,5971968⟩ 0 (by decide +kernel) t
  change orbit (5308409+5308416*t) 3=5971961+5971968*t at MY
  have YJ : Y j=5308409+5308416*t := by unfold Y j; omega
  have YA : Y a=5971961+5971968*t := by unfold Y a; omega
  rw [←YJ,←YA] at MY
  have D:Converges (Y a) := by
    have H:Converges (orbit (Y j) 3) := (converges_shift (Y j) 3).mpr CY
    rwa [MY] at H
  exact LM.1.2 D

theorem exclude {h c : Nat} (hh : 13≤h) (hc : 0<c) (div : c%27=0) :
    ¬WMin (2^h*c-1) false := by
  let w:=2^(h-13)*(c/27)
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have E : c=27*(c/27) := by omega
  have D : 2^h*c=221184*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 2^(13+(h-13))*(27*(c/27)) := congrArg (fun z : Nat => 2^(13+(h-13))*z) E
      _ = 221184*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,show (221184:Nat)=8192*27 by decide]; ac_rfl
  rw [D,show 221184*w-1=221183+221184*(w-1) by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeTailOneF
