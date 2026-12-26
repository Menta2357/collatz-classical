import ShadowOrientedTernaryDeepCut
namespace ShadowOrientedTernaryDeepCutSharp
open ShadowOrientedTernaryDeepCut ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance
set_option maxHeartbeats 1500000

theorem scaledMargin {q b A B : Nat} (qb : b≤q) (b6 : 6≤b)
    (base : 4*A*2^(b-6)≤B*3^b) :
    4*A*2^(q-6)≤B*3^q := by
  let r := q-b
  have P : 2^(q-6)=2^(b-6)*2^r := by
    have H : q-6=(b-6)+r := by unfold r; omega
    exact (congrArg (fun k : Nat => 2^k) H).trans (Nat.pow_add 2 (b-6) r)
  have Q : 3^q=3^b*3^r := by
    have H : q=b+r := by unfold r; omega
    exact (congrArg (fun k : Nat => 3^k) H).trans (Nat.pow_add 3 b r)
  have H : 2^r≤3^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  rw [P,Q,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul base H

theorem excludeSharp {a q c : Nat} (hc : 0<c) (eq : 3^q*c=4*a+3)
    (r : Bool) (bound : if r then 12≤q else 7≤q) : ¬Minimal a r := by
  intro LM
  have q6 : 6≤q := by cases r <;> simp only [Bool.false_eq_true,if_false,if_true] at bound <;> omega
  let k := 2^(q-6)*c
  have kp : 0<k := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  let t := k-1
  have K : k=1+t := by unfold t; omega
  have W : 2^q*c=64*k := by
    unfold k
    have E : 2^q=2^6*2^(q-6) := by
      calc
        _ = 2^(6+(q-6)) := congrArg (fun z : Nat => 2^z) (by omega)
        _ = _ := Nat.pow_add 2 6 (q-6)
    rw [E,show (2:Nat)^6=64 by decide,Nat.mul_assoc]
  obtain ⟨S1,S2,S3⟩ := shortCut t
  obtain ⟨L,R⟩ := smallPair hc eq
  have P1 : 2^q*c-1=63+64*t := by omega
  have P2 : 2^q*(9*c)-1=575+576*t := by
    rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W]
    omega
  rw [P1] at L
  rw [P2,S2] at R
  cases r
  · have q7 : 7≤q := bound
    have G := Nat.mul_le_mul_right c
      (scaledMargin (q:=q) (b:=7) (A:=6561) (B:=27) q7 (by decide) (by decide))
    rw [Nat.mul_assoc (4*6561),Nat.mul_assoc 27,eq] at G
    change 4*6561*k≤27*(4*a+3) at G
    have Y1 : Y (242+243*t)<Y a := by unfold Y; omega
    have X2 : X (191+192*t)<Y a := by unfold X Y; omega
    have B := LM.1
    have C1 := S1.mp (L.mpr B.1)
    have C2 := payForward LM Y1 C1
    have C3 := payReverse LM X2 (S3.mpr C2)
    exact B.2 (R.mp C3)
  · have q12 : 12≤q := bound
    have G := Nat.mul_le_mul_right c
      (scaledMargin (q:=q) (b:=12) (A:=5184) (B:=3) q12 (by decide) (by decide))
    rw [Nat.mul_assoc (4*5184),Nat.mul_assoc 3,eq] at G
    change 4*5184*k≤3*(4*a+3) at G
    have X1 : X (242+243*t)<X a := by unfold X; omega
    have Y2 : Y (191+192*t)<X a := by unfold X Y; omega
    have B := LM.1
    have C2 := payForward LM Y2 (R.mpr B.1)
    have C1 := payReverse LM X1 (S3.mp C2)
    exact B.2 (L.mp (S1.mpr C1))
end ShadowOrientedTernaryDeepCutSharp
