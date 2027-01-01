import ShadowOrientedNegativeTail1RRegion7
namespace ShadowOrientedNegativeTail2RRegion7Coprime
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (1073741822+1610612736*t) true := by
  intro LM
  let a:=1073741822+1610612736*t
  let w:=2+3*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 7*(905969664*w)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; omega
  have C:=ShadowOrientedNegativeHighTwoPhase2.region LM (w:=w) (by unfold w; omega) B
  have M:=meet_sound ⟨3221225468,4831838208⟩ 4 ⟨1811939327,2717908992⟩ 0 (by decide +kernel) t
  change orbit (3221225468+4831838208*t) 4=1811939327+2717908992*t at M
  have E0 : X a=3221225468+4831838208*t := by unfold X a; omega
  have E1 : 905969664*w-1=1811939327+2717908992*t := by unfold w; omega
  rw [←E0,←E1] at M
  exact LM.1.2 ((converges_shift (X a) 4).mp (M.symm ▸ C))

theorem exclude {h c : Nat} (hh : 29≤h)
    (guard : (2^(h-29)*c)%3=2) : ¬WMin (2^h*c-2) true := by
  let w:=2^(h-29)*c
  have W : w=2+3*(w/3) := by change w%3=2 at guard; omega
  have D : 2^h*c=536870912*w := by
    calc
      2^h*c = 2^(29+(h-29))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 536870912*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^29=536870912 by decide,Nat.mul_assoc]
  rw [D,W,show 536870912*(2+3*(w/3))-2=1073741822+1610612736*(w/3) by omega]
  exact excludeBase (w/3)
end ShadowOrientedNegativeTail2RRegion7Coprime
