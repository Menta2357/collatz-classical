import ShadowOrientedNegativeTailFifteenR
import ShadowOrientedNegativeCycleBridgeSharp
namespace ShadowOrientedNegativeTail31R
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
set_option maxHeartbeats 1500000
theorem excludeBase (t : Nat) : ¬WMin (24545+24576*t) true := by
  intro LM
  let a:=24545+24576*t
  let w:=t+1
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 21*(1728*(8*w))≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; omega
  have P : 20*(27*(2^2*(128*w)))≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; simp only [Nat.reducePow,Nat.mul_assoc]; omega
  have R : 68*(3456*w-1+1)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; unfold a w X; omega
  have C:=ShadowOrientedRegion68V2.region LM (n:=3456*w-1) (by unfold w; omega) R
  have T:=ShadowOrientedNegativePowerSharp.chainTwo LM (d:=128*w) (by unfold w; omega) 2 P
  have H1 : 27*(128*w)-1=3456*w-1 := by omega
  have H2 : 27*(2^2*(128*w))-1=1728*(8*w)-1 := by simp only [Nat.reducePow,Nat.mul_assoc]; omega
  rw [H1,H2] at T
  have A:Converges (1728*(8*w)-1):=T.mp C
  have J:=ShadowOrientedNegativeCycleBridgeSharp.bridge17 LM (d:=8*w) (by unfold w; omega) B
  have K:=J.mpr A
  have M:=meet_sound ⟨73637,73728⟩ 4 ⟨13807,13824⟩ 0 (by decide +kernel) t
  change orbit (73637+73728*t) 4=13807+13824*t at M
  have E0 : X a=73637+73728*t := by unfold X a; omega
  have E1 : 1728*(8*w)-17=13807+13824*t := by unfold w; omega
  rw [←E0,←E1] at M
  exact LM.1.2 ((converges_shift (X a) 4).mp (M.symm ▸ K))

theorem exclude {h c : Nat} (hh : 13≤h) (hc : 0<c) (div : c%3=0) :
    ¬WMin (2^h*c-31) true := by
  let w:=2^(h-13)*(c/3)
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have E : c=3*(c/3) := by omega
  have D : 2^h*c=24576*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 2^(13+(h-13))*(3*(c/3)) := congrArg (fun z : Nat => 2^(13+(h-13))*z) E
      _ = 24576*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,show (24576:Nat)=8192*3 by decide]; ac_rfl
  rw [D,show 24576*w-31=24545+24576*(w-1) by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeTail31R
