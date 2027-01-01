import ShadowOrientedRegion27Inverse
namespace ShadowOrientedRegionCompensatedInverse
open Phase85Unweighted ShadowOrientedPrice43NarrowDual
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root0 : Prog := ⟨428235954676,2507653251072⟩
def target0 : Prog := ⟨100254599357,587068342272⟩
def path0 : List ShadowOrientedRegion42VetoFrontierRows.Link := [.physical ⟨10277662912240,60183678025728⟩ 0 3,
  .physical ⟨601527596143,3522410053632⟩ 5 12,
  .physical ⟨534691196571,3131031158784⟩ 0 3,
  .physical ⟨902291394215,5283615080448⟩ 4 0,
  .edge ⟨.drop ⟨33418199785,195689447424⟩,⟨100254599357,587068342272⟩⟩,
  .physical ⟨534691196570,3131031158784⟩ 0 4,
  .physical ⟨267345598285,1565515579392⟩ 1 0,
  .physical ⟨200509198714,1174136684544⟩ 2 0,
  .physical ⟨100254599357,587068342272⟩ 1 0]
theorem exclude0 (t : Nat) : ¬WMin (root0.at t) true := ShadowOrientedRegion81Over2LocalDescentRowsV2.exclude root0 target0 true path0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) t

open CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem inverseFamily (t : Nat) :
    Converges (3+8*t) ↔ Converges (4+9*t) := by
  have E := meet_sound ⟨3,8⟩ 3 ⟨4,9⟩ 0 (by decide +kernel) t
  change orbit (3+8*t) 3=4+9*t at E
  have H := converges_shift (3+8*t) 3
  rw [E] at H
  exact H.symm

theorem region36 {o n : Nat} {rev : Bool} (LM : WMin o rev)
    (mod9 : n%9=4) (bound : 36*n+18≤score o rev) : Converges n := by
  let t:=n/9
  have N : n=4+9*t := by unfold t; omega
  have Q : 0<3+8*t := by omega
  have B : 81*(3+8*t+1)≤2*score o rev := by omega
  have C := ShadowOrientedRegion81Over2.region LM Q B
  rw [N]
  exact (inverseFamily t).mp C

theorem region24 {o n : Nat} {rev : Bool} (LM : WMin o rev)
    (mod27 : n%27=13) (bound : 24*n+12≤score o rev) : Converges n := by
  let t:=n/27
  have N : n=13+27*t := by unfold t; omega
  have Q : (11+24*t)%3=2 := by omega
  have B : 27*(11+24*t+1)≤score o rev := by omega
  have C := ShadowOrientedRegion27Inverse.region LM Q B
  have C' : Converges (3+8*(1+3*t)) := by
    have E : 3+8*(1+3*t)=11+24*t := by omega
    rwa [E]
  have H := (inverseFamily (1+3*t)).mp C'
  have E : 4+9*(1+3*t)=n := by omega
  rwa [E] at H
end ShadowOrientedRegionCompensatedInverse
