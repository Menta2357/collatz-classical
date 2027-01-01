import ShadowOrientedNegativeHighTwoPhase2
namespace ShadowOrientedNegativeTail2RRegion7
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (1610612734+2415919104*t) true := by
  intro LM
  let a:=1610612734+2415919104*t
  let w:=2+3*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 7*(905969664*w)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; omega
  have C:=ShadowOrientedNegativeHighTwoPhase2.region LM (w:=w) (by unfold w; omega) B
  have M:=meet_sound ⟨4831838204,7247757312⟩ 3 ⟨1811939327,2717908992⟩ 0 (by decide +kernel) t
  change orbit (4831838204+7247757312*t) 3=1811939327+2717908992*t at M
  have E0 : X a=4831838204+7247757312*t := by unfold X a; omega
  have E1 : 905969664*w-1=1811939327+2717908992*t := by unfold w; omega
  rw [←E0,←E1] at M
  exact LM.1.2 ((converges_shift (X a) 3).mp (M.symm ▸ C))

theorem exclude {h c : Nat} (hh : 28≤h) (div : c%3=0)
    (guard : (2^(h-28)*(c/3))%3=2) : ¬WMin (2^h*c-2) true := by
  let w:=2^(h-28)*(c/3)
  have W : w=2+3*(w/3) := by change w%3=2 at guard; omega
  have E : c=3*(c/3) := by omega
  have D : 2^h*c=805306368*w := by
    calc
      2^h*c = 2^(28+(h-28))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 2^(28+(h-28))*(3*(c/3)) := congrArg (fun z : Nat => 2^(28+(h-28))*z) E
      _ = 805306368*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^28=268435456 by decide,show (805306368:Nat)=268435456*3 by decide]; ac_rfl
  rw [D,W,show 805306368*(2+3*(w/3))-2=1610612734+2415919104*(w/3) by omega]
  exact excludeBase (w/3)
end ShadowOrientedNegativeTail2RRegion7
