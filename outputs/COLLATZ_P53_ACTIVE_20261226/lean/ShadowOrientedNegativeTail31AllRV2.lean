import ShadowOrientedNegativeTail12R
namespace ShadowOrientedNegativeTail31AllRV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000
def root : Prog := ⟨8161,8192⟩
def budget : Prog := ⟨24485,24576⟩
def terminal : Prog := ⟨215,216⟩
def path : List Edge := [⟨.forward,⟨36728,36864⟩⟩,
  ⟨.forward,⟨18364,18432⟩⟩,
  ⟨.forward,⟨9182,9216⟩⟩,
  ⟨.forward,⟨4591,4608⟩⟩,
  ⟨.forward,⟨6887,6912⟩⟩,
  ⟨.forward,⟨10331,10368⟩⟩,
  ⟨.forward,⟨15497,15552⟩⟩,
  ⟨.forward,⟨23246,23328⟩⟩,
  ⟨.forward,⟨11623,11664⟩⟩,
  ⟨.forward,⟨17435,17496⟩⟩,
  ⟨.drop ⟨645,648⟩,⟨1937,1944⟩⟩,
  ⟨.drop ⟨71,72⟩,⟨215,216⟩⟩]
theorem valid : ShadowOrientedExternalChecker.pathOK budget true (xp root) terminal path=true := by decide +kernel
theorem excludeBase (t : Nat) : ¬WMin (8161+8192*t) true := by
  intro LM
  let a:=8161+8192*t
  change WMin a true at LM
  have E : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,E]
  have B : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; change 4*(24485+24576*t)≤4*(3*(8161+8192*t)+2); omega
  have R : 68*(terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]; change 68*(215+216*t+1)≤4*(3*(8161+8192*t)+2); omega
  have init : State (xp root) true t := by
    change ¬Converges ((xp root).at t)
    rw [xp_at]; exact LM.1.2
  have C:=ShadowOrientedRegion68V2.region (n:=terminal.at t) LM (by change 0<215+216*t; omega) R
  exact ShadowOrientedWeightedExternalPathV2.pathSound valid t LM B init C
theorem exclude {h c : Nat} (hh : 13≤h) (hc : 0<c) :
    ¬WMin (2^h*c-31) true := by
  let w:=2^(h-13)*c
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  have D : 2^h*c=8192*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 8192*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
  rw [D,show 8192*w-31=8161+8192*(w-1) by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeTail31AllRV2
