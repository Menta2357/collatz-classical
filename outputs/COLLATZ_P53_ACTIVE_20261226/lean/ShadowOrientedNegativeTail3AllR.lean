import ShadowOrientedNegativeTail31AllRV2
namespace ShadowOrientedNegativeTail3AllR
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (524285+524288*t) true := by
  intro LM
  let a:=524285+524288*t
  let j:=73727+73728*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have J : j%8192=8191 ∧ j%3≠0 := by unfold j; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have T : ShadowOrientedPrice43NarrowDual.score j false=3*Y j := by
    simp [ShadowOrientedPrice43NarrowDual.score,J]
  have B : ShadowOrientedPrice43NarrowDual.score j false<ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S,T]; unfold a j X Y; omega
  have R : 68*(65535+65536*t+1)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a X; omega
  have C:=ShadowOrientedRegion68V2.region (n:=65535+65536*t) LM (by omega) R
  have M:=meet_sound ⟨65535,65536⟩ 3 ⟨221183,221184⟩ 0 (by decide +kernel) t
  change orbit (65535+65536*t) 3=221183+221184*t at M
  have XJ : X j=221183+221184*t := by unfold X j; omega
  have JX:= (converges_shift (65535+65536*t) 3).mpr C
  rw [M,←XJ] at JX
  have JY:=payF LM B JX
  have P:=meet_sound ⟨1572857,1572864⟩ 6 ⟨1990649,1990656⟩ 0 (by decide +kernel) t
  change orbit (1572857+1572864*t) 6=1990649+1990656*t at P
  have XA:X a=1572857+1572864*t := by unfold X a; omega
  have YJ:Y j=1990649+1990656*t := by unfold Y j; omega
  rw [←XA,←YJ] at P
  exact LM.1.2 ((converges_shift (X a) 6).mp (P.symm ▸ JY))

theorem exclude {h c : Nat} (hh : 19≤h) (hc : 0<c) :
    ¬WMin (2^h*c-3) true := by
  let w:=2^(h-19)*c
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  have D : 2^h*c=524288*w := by
    calc
      2^h*c = 2^(19+(h-19))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 524288*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^19=524288 by decide,Nat.mul_assoc]
  rw [D,show 524288*w-3=524285+524288*(w-1) by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeTail3AllR
