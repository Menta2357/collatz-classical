import ShadowOrientedNegativeSeed214Sample
namespace ShadowOrientedNegativeException23
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open ShadowOrientedExternalChecker ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowOrientedNegativePrefix
set_option maxHeartbeats 1500000

def left : Prog := ⟨13436911,13436928⟩
def right : Prog := ⟨3779131,3779136⟩
def terminal : Prog := ⟨7558265,7558272⟩
def budget : Prog := ⟨50331581,50331648⟩
def P : List Edge := [⟨.backward,⟨26873822,26873856⟩⟩,⟨.drop ⟨995326,995328⟩,⟨2985980,2985984⟩⟩,⟨.forward,⟨1492990,1492992⟩⟩,⟨.forward,⟨746495,746496⟩⟩,⟨.lift ⟨248831,248832⟩,⟨6718457,6718464⟩⟩,⟨.forward,⟨10077686,10077696⟩⟩,⟨.forward,⟨5038843,5038848⟩⟩,⟨.forward,⟨7558265,7558272⟩⟩]
def Q : List Edge := [⟨.backward,⟨7558262,7558272⟩⟩,⟨.backward,⟨5038841,5038848⟩⟩,⟨.drop ⟨186623,186624⟩,⟨559871,559872⟩⟩,⟨.forward,⟨839807,839808⟩⟩,⟨.lift ⟨279935,279936⟩,⟨7558265,7558272⟩⟩]

theorem valid : ShadowOrientedExternalChecker.pathOK budget true left terminal P=true ∧
  ShadowOrientedExternalChecker.pathOK budget false right terminal Q=true := by decide +kernel

theorem excludeBase (t : Nat) : ¬WMin (16777216*(t+1)-23) true := by
  let a:=16777216*(t+1)-23
  intro LM
  have E1 : X a+67=2^24*(3*(t+1)) := by unfold a X; simp only [Nat.reducePow]; omega
  have E2 : Y a+601=2^24*(27*(t+1)) := by unfold a Y; simp only [Nat.reducePow]; omega
  have NX:=ShadowOrientedNegativeCycleAllTails.normalizeTo E1 (k:=13) (by decide) (b:=17) (by decide +kernel)
  have NY:=ShadowOrientedNegativeCycleAllTails.normalizeTo E2 (k:=18) (by decide) (b:=5) (by decide +kernel)
  have DX : 2^(24-13)*(3^minusOdd 67 13*(3*(t+1)))-17=left.at t := by
    rw [show minusOdd 67 13=7 by decide +kernel]
    change 2^(24-13)*(3^7*(3*(t+1)))-17=13436911+13436928*t
    simp only [Nat.reduceSub,Nat.reducePow]; omega
  have DY : 2^(24-18)*(3^minusOdd 601 18*(27*(t+1)))-5=right.at t := by
    rw [show minusOdd 601 18=7 by decide +kernel]
    change 2^(24-18)*(3^7*(27*(t+1)))-5=3779131+3779136*t
    simp only [Nat.reduceSub,Nat.reducePow]; omega
  rw [DX] at NX
  rw [DY] at NY
  have R : a%8192≠5460 := by unfold a; omega
  have S : ShadowOrientedPrice43NarrowDual.score a true=4*X a := by
    simp [ShadowOrientedPrice43NarrowDual.score,R]
  have B : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a true := by
    rw [S]
    change 4*(50331581+50331648*t)≤4*(3*a+2)
    unfold a; omega
  have L : State left true t := fun h => LM.1.2 (NX.mpr h)
  have R0 : State right false t := NY.mp LM.1.1
  exact ShadowOrientedWeightedExternalPathV2.pathSound valid.1 t LM B L
    (ShadowOrientedWeightedExternalPathV2.pathSound valid.2 t LM B R0)

theorem exclude {h c : Nat} (hh : 24≤h) (cp : 0<c) : ¬WMin (2^h*c-23) true := by
  let w:=2^(h-24)*c
  have wp : 0<w := Nat.mul_pos (Nat.pow_pos (by decide)) cp
  have D : 2^h*c=16777216*w := by
    calc
      2^h*c = 2^(24+(h-24))*c := congrArg (fun z : Nat => 2^z*c) (by omega)
      _ = 16777216*w := by unfold w; rw [Nat.pow_add,show (2:Nat)^24=16777216 by decide,Nat.mul_assoc]
  rw [D,show w=(w-1)+1 by omega]
  exact excludeBase (w-1)
end ShadowOrientedNegativeException23
