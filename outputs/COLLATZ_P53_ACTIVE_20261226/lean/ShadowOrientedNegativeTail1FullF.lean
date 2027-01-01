import ShadowOrientedNegativeTail31AllRV2
namespace ShadowOrientedNegativeTail1FullF
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (65535+196608*t) false := by
  intro LM
  let a:=65535+196608*t
  let j:=73727+221184*t
  change WMin a false at LM
  have E : a%3=0 := by unfold a; omega
  have J : j%8192=8191 ∧ j%3≠0 := by unfold j; omega
  have S : ShadowOrientedPrice43NarrowDual.score a false=4*Y a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have T : ShadowOrientedPrice43NarrowDual.score j false=3*Y j := by
    simp [ShadowOrientedPrice43NarrowDual.score,J]
  have B : ShadowOrientedPrice43NarrowDual.score j false<ShadowOrientedPrice43NarrowDual.score a false := by
    rw [S,T]; unfold a j Y; omega
  have R : 68*(98303+294912*t+1)≤ShadowOrientedPrice43NarrowDual.score a false := by
    rw [S]; unfold a Y; omega
  have C:=ShadowOrientedRegion68V2.region (n:=98303+294912*t) LM (by omega) R
  have M:=meet_sound ⟨98303,294912⟩ 2 ⟨221183,663552⟩ 0 (by decide +kernel) t
  change orbit (98303+294912*t) 2=221183+663552*t at M
  have XJ : X j=221183+663552*t := by unfold X j; omega
  have JX:= (converges_shift (98303+294912*t) 2).mpr C
  rw [M,←XJ] at JX
  have JY:=payF LM B JX
  have P:=meet_sound ⟨1769465,5308416⟩ 3 ⟨1990649,5971968⟩ 0 (by decide +kernel) t
  change orbit (1769465+5308416*t) 3=1990649+5971968*t at P
  have YA:Y a=1769465+5308416*t := by unfold Y a; omega
  have YJ:Y j=1990649+5971968*t := by unfold Y j; omega
  rw [←YA,←YJ] at P
  exact LM.1.2 ((converges_shift (Y a) 3).mp (P.symm ▸ JY))

theorem exclude {h c : Nat} (hh : 16≤h) (guard : (2^(h-16)*c)%3=1) :
    ¬WMin (2^h*c-1) false := by
  let w:=2^(h-16)*c
  have E : w=1+3*(w/3) := by change w%3=1 at guard; omega
  have D : 2^h*c=65536*w := by
    calc
      2^h*c = 2^(16+(h-16))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 65536*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^16=65536 by decide,Nat.mul_assoc]
  rw [D,E,show 65536*(1+3*(w/3))-1=65535+196608*(w/3) by omega]
  exact excludeBase (w/3)
end ShadowOrientedNegativeTail1FullF
