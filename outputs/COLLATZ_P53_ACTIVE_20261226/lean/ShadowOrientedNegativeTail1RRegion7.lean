import ShadowOrientedNegativeTail2RRegion7
namespace ShadowOrientedNegativeTail1RRegion7
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (1358954495+2038431744*t) true := by
  intro LM
  let a:=1358954495+2038431744*t
  let w:=2+3*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 7*(905969664*w)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; omega
  have C:=ShadowOrientedNegativeHighTwoPhase2.region LM (w:=w) (by unfold w; omega) B
  have M:=meet_sound ⟨1811939327,2717908992⟩ 2 ⟨4076863487,6115295232⟩ 0 (by decide +kernel) t
  change orbit (1811939327+2717908992*t) 2=4076863487+6115295232*t at M
  have E0 : X a=4076863487+6115295232*t := by unfold X a; omega
  have E1 : 905969664*w-1=1811939327+2717908992*t := by unfold w; omega
  rw [←E0,←E1] at M
  have H := (converges_shift (905969664*w-1) 2).mpr C
  rw [M] at H
  exact LM.1.2 H

theorem exclude {h c : Nat} (hh : 23≤h) (div : c%81=0)
    (guard : (2^(h-23)*(c/81))%3=2) : ¬WMin (2^h*c-1) true := by
  let w:=2^(h-23)*(c/81)
  have W : w=2+3*(w/3) := by change w%3=2 at guard; omega
  have E : c=81*(c/81) := by omega
  have D : 2^h*c=679477248*w := by
    calc
      2^h*c = 2^(23+(h-23))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 2^(23+(h-23))*(81*(c/81)) := congrArg (fun z : Nat => 2^(23+(h-23))*z) E
      _ = 679477248*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^23=8388608 by decide,show (679477248:Nat)=8388608*81 by decide]; ac_rfl
  rw [D,W,show 679477248*(2+3*(w/3))-1=1358954495+2038431744*(w/3) by omega]
  exact excludeBase (w/3)
end ShadowOrientedNegativeTail1RRegion7
