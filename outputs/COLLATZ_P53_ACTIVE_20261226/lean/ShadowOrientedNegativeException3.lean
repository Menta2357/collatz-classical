import ShadowOrientedNegativeException23
namespace ShadowOrientedNegativeException3
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowOrientedNegativePrefix
set_option maxHeartbeats 1500000

def left : Prog := ⟨20731,62208⟩
def right : Prog := ⟨62191,186624⟩
def terminal : Prog := ⟨16379,49152⟩
def budget : Prog := ⟨24569,73728⟩
def P : List Edge := [⟨.backward,⟨41462,124416⟩⟩,⟨.backward,⟨27641,82944⟩⟩,⟨.backward,⟨18427,55296⟩⟩,⟨.backward,⟨36854,110592⟩⟩,⟨.backward,⟨24569,73728⟩⟩,⟨.backward,⟨16379,49152⟩⟩]
def Q : List Edge := [⟨.backward,⟨124382,373248⟩⟩,⟨.drop ⟨4606,13824⟩,⟨13820,41472⟩⟩,⟨.backward,⟨27640,82944⟩⟩,⟨.backward,⟨55280,165888⟩⟩,⟨.backward,⟨110560,331776⟩⟩,⟨.backward,⟨221120,663552⟩⟩,⟨.backward,⟨147413,442368⟩⟩,⟨.drop ⟨5459,16384⟩,⟨16379,49152⟩⟩]

theorem valid : ShadowOrientedExternalChecker.pathOK budget true left terminal P=true ∧
  ShadowOrientedExternalChecker.pathOK budget false right terminal Q=true := by decide +kernel

theorem excludeBase (t : Nat) : ¬WMin (8192*(1+3*t)-3) true := by
  let a:=8192*(1+3*t)-3
  intro LM
  have E1 : X a+7=2^13*(3*(1+3*t)) := by unfold a X; simp only [Nat.reducePow]; omega
  have E2 : Y a+61=2^13*(27*(1+3*t)) := by unfold a Y; simp only [Nat.reducePow]; omega
  have NX:=ShadowOrientedNegativeCycleAllTails.normalizeTo E1 (k:=5) (by decide) (b:=5) (by decide +kernel)
  have NY:=ShadowOrientedNegativeCycleAllTails.normalizeTo E2 (k:=5) (by decide) (b:=17) (by decide +kernel)
  have DX : 2^(13-5)*(3^minusOdd 7 5*(3*(1+3*t)))-5=left.at t := by
    rw [show minusOdd 7 5=3 by decide +kernel]
    change 2^(13-5)*(3^3*(3*(1+3*t)))-5=20731+62208*t
    simp only [Nat.reduceSub,Nat.reducePow]; omega
  have DY : 2^(13-5)*(3^minusOdd 61 5*(27*(1+3*t)))-17=right.at t := by
    rw [show minusOdd 61 5=2 by decide +kernel]
    change 2^(13-5)*(3^2*(27*(1+3*t)))-17=62191+186624*t
    simp only [Nat.reduceSub,Nat.reducePow]; omega
  rw [DX] at NX
  rw [DY] at NY
  have R : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,R]
  have B : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]
    change 4*(24569+73728*t)≤4*(3*a+2)
    unfold a; omega
  have L : State left true t := fun h => LM.1.2 (NX.mpr h)
  have R0 : State right false t := NY.mp LM.1.1
  exact ShadowOrientedWeightedExternalPathV2.pathSound valid.1 t LM B L
    (ShadowOrientedWeightedExternalPathV2.pathSound valid.2 t LM B R0)

theorem exclude {h c : Nat} (hh : 13≤h) (guard : (2^(h-13)*c)%3=1) : ¬WMin (2^h*c-3) true := by
  let w:=2^(h-13)*c
  have E : w=1+3*(w/3) := by change w%3=1 at guard; omega
  have D : 2^h*c=8192*w := by
    calc
      2^h*c = 2^(13+(h-13))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 8192*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^13=8192 by decide,Nat.mul_assoc]
  rw [D,E]
  exact excludeBase (w/3)
end ShadowOrientedNegativeException3
