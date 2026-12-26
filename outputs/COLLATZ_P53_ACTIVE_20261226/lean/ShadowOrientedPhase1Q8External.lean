import ShadowOrientedPrice43Plan
namespace ShadowOrientedPhase1Q8External
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedPrice43Selective
set_option maxHeartbeats 1500000

theorem physicalEq (p : Prog) (k : Nat) (q : Prog) (l : Nat)
    (ok : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have A := converges_shift (p.at t) k
  rw [E] at A
  exact A.symm.trans (converges_shift (q.at t) l)

/-- Four paid transfers, all under the selective score of the real origin. -/
theorem q8 {o : Nat} {r : Bool} (LM : WMin o r) (t : Nat)
    (budget : 3*(3881+3888*t)<ShadowOrientedPrice43Selective.score o r) :
    Converges (63+64*t) → Converges (575+576*t) := by
  let j1:=71+72*t
  let j2:=63+64*t
  let j3:=127+128*t
  let j4:=143+144*t
  have X1 : X j1=215+216*t := by unfold X j1; omega
  have Y1 : Y j1=1937+1944*t := by unfold Y j1; omega
  have X2 : X j2=191+192*t := by unfold X j2; omega
  have Y2 : Y j2=1721+1728*t := by unfold Y j2; omega
  have X3 : X j3=383+384*t := by unfold X j3; omega
  have Y3 : Y j3=3449+3456*t := by unfold Y j3; omega
  have X4 : X j4=431+432*t := by unfold X j4; omega
  have Y4 : Y j4=3881+3888*t := by unfold Y j4; omega
  have low1 : (9*j1+7)%2048≠0 := by unfold j1; omega
  have low4 : (9*j4+7)%2048≠0 := by unfold j4; omega
  have P1 : ShadowOrientedPrice43Selective.score j1 false<ShadowOrientedPrice43Selective.score o r := by
    have E : ShadowOrientedPrice43Selective.score j1 false=3*(1937+1944*t) := by
      simp [ShadowOrientedPrice43Selective.score,low1,Y1]
    rw [E]
    have H : 3*(1937+1944*t)<3*(3881+3888*t) := by omega
    exact Nat.lt_trans H budget
  have P2 : ShadowOrientedPrice43Selective.score j2 true<ShadowOrientedPrice43Selective.score o r := by
    change 3*X j2<_
    rw [X2]
    omega
  have P3 : ShadowOrientedPrice43Selective.score j3 true<ShadowOrientedPrice43Selective.score o r := by
    change 3*X j3<_
    rw [X3]
    omega
  have P4 : ShadowOrientedPrice43Selective.score j4 false<ShadowOrientedPrice43Selective.score o r := by
    have H : ShadowOrientedPrice43Selective.score j4 false=3*(3881+3888*t) := by
      simp [ShadowOrientedPrice43Selective.score,low4,Y4]
    rwa [H]
  have A := physicalEq ⟨63,64⟩ 3 ⟨215,216⟩ 0 (by decide +kernel) t
  have B := physicalEq ⟨1721,1728⟩ 3 ⟨1937,1944⟩ 0 (by decide +kernel) t
  have C := physicalEq ⟨191,192⟩ 2 ⟨431,432⟩ 0 (by decide +kernel) t
  have D := physicalEq ⟨3449,3456⟩ 3 ⟨3881,3888⟩ 0 (by decide +kernel) t
  have E := physicalEq ⟨383,384⟩ 1 ⟨575,576⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at A B C D E
  rw [←X1] at A
  rw [←Y2,←Y1] at B
  rw [←X2,←X4] at C
  rw [←Y3,←Y4] at D
  rw [←X3] at E
  intro good
  exact E.mp (payR LM P3 (D.mpr (payF LM P4
    (C.mp (payR LM P2 (B.mpr (payF LM P1 (A.mp good))))))))

theorem child {o a q c : Nat} {r : Bool} (LM : WMin o r)
    (hq : 6≤q) (hc : 0<c) (eq : 3^q*c=4*a+3)
    (budget : 3*(3888*(2^(q-6)*c)-7)<ShadowOrientedPrice43Selective.score o r) :
    Converges (X a) → Converges (Y a) := by
  let z:=2^(q-6)*c
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  let t:=z-1
  have T : z=1+t := by unfold t; omega
  have W : 2^q*c=64*z := by
    unfold z
    have E : 2^q=64*2^(q-6) := by
      calc
        _ = 2^(6+(q-6)) := congrArg (fun x : Nat => 2^x) (by omega)
        _ = _ := by rw [Nat.pow_add,show (2:Nat)^6=64 by decide]
    rw [E,Nat.mul_assoc]
  have P1 : 2^q*c-1=63+64*t := by omega
  have P2 : 2^q*(9*c)-1=575+576*t := by
    rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W,T]; omega
  obtain ⟨A,B⟩ := ShadowOrientedTernaryDeepCut.smallPair hc eq
  rw [P1] at A
  rw [P2] at B
  have price : 3*(3881+3888*t)<ShadowOrientedPrice43Selective.score o r := by
    change 3*(3888*z-7)<_ at budget
    omega
  intro hx
  exact B.mp (q8 LM t price (A.mpr hx))
end ShadowOrientedPhase1Q8External
