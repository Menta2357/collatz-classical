import ShadowOrientedTernaryDeepCutSharp
namespace ShadowOrientedTernaryDeepCutOpt
open ShadowOrientedTernaryDeepCut ShadowOrientedTernaryDeepCutSharp
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

theorem shortCut (t : Nat) :
    (Converges (63+64*t) ↔ Converges (X (161+162*t))) ∧
    (Converges (575+576*t) ↔ Converges (X (127+128*t))) ∧
    (Converges (Y (127+128*t)) ↔ Converges (Y (161+162*t))) := by
  have L := meet_sound ⟨63,64⟩ 5 ⟨485,486⟩ 0 (by decide +kernel) t
  have R := meet_sound ⟨383,384⟩ 1 ⟨575,576⟩ 0 (by decide +kernel) t
  have A := meet_sound ⟨3449,3456⟩ 5 ⟨2911,2916⟩ 0 (by decide +kernel) t
  have B := meet_sound ⟨2911,2916⟩ 1 ⟨4367,4374⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R A B
  rw [show 485+486*t=X (161+162*t) by unfold X; omega] at L
  rw [show 383+384*t=X (127+128*t) by unfold X; omega] at R
  rw [show 3449+3456*t=Y (127+128*t) by unfold Y; omega] at A
  rw [show 4367+4374*t=Y (161+162*t) by unfold Y; omega] at B
  have H := converges_shift (63+64*t) 5
  rw [L] at H
  have J := converges_shift (X (127+128*t)) 1
  rw [R] at J
  have K := converges_shift (Y (127+128*t)) 5
  rw [A] at K
  have T := converges_shift (2911+2916*t) 1
  rw [B] at T
  exact ⟨H.symm,J,K.symm.trans T.symm⟩

/-- Smaller paid prices via one verified inverse on each arm. -/
theorem excludeOpt {a q c : Nat} (hc : 0<c) (eq : 3^q*c=4*a+3)
    (r : Bool) (bound : if r then 11≤q else 6≤q) : ¬Minimal a r := by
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
  rw [P2] at R
  cases r
  · have G := Nat.mul_le_mul_right c
      (scaledMargin (q:=q) (b:=6) (A:=4374) (B:=27) q6 (by decide) (by decide))
    rw [Nat.mul_assoc (4*4374),Nat.mul_assoc 27,eq] at G
    change 4*4374*k≤27*(4*a+3) at G
    have Y1 : Y (161+162*t)<Y a := by unfold Y; omega
    have X2 : X (127+128*t)<Y a := by unfold X Y; omega
    have B := LM.1
    have C1 := S1.mp (L.mpr B.1)
    have C2 := payForward LM Y1 C1
    have C3 := payReverse LM X2 (S3.mpr C2)
    exact B.2 (R.mp (S2.mpr C3))
  · have q11 : 11≤q := bound
    have G := Nat.mul_le_mul_right c
      (scaledMargin (q:=q) (b:=11) (A:=3456) (B:=3) q11 (by decide) (by decide))
    rw [Nat.mul_assoc (4*3456),Nat.mul_assoc 3,eq] at G
    change 4*3456*k≤3*(4*a+3) at G
    have X1 : X (161+162*t)<X a := by unfold X; omega
    have Y2 : Y (127+128*t)<X a := by unfold X Y; omega
    have B := LM.1
    have C2 := payForward LM Y2 (S2.mp (R.mpr B.1))
    have C1 := payReverse LM X1 (S3.mp C2)
    exact B.2 (L.mp (S1.mpr C1))
end ShadowOrientedTernaryDeepCutOpt
