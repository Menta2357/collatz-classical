import ShadowOrientedRecoverAll
namespace ShadowOrientedTernaryDeepCut
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- Historical EO suffix, used at the original 3-adic valuation.
    This is coalescence of both arms with the small offset-8 pair. -/
theorem smallPair {a q c : Nat} (hc : 0<c) (eq : 3^q*c=4*a+3) :
    (Converges (2^q*c-1) ↔ Converges (X a)) ∧
    (Converges (2^q*(9*c)-1) ↔ Converges (Y a)) := by
  have L := (Base0Direct27.oddPrefix q c hc).1
  have R := (Base0Direct27.oddPrefix q (9*c) (by omega)).1
  rw [eq,show 4*a+3-1=2+2^2*a by omega] at L
  have E : 3^q*(9*c)-1=26+2^2*(9*a) := by
    rw [show 3^q*(9*c)=9*(3^q*c) by ac_rfl,eq]
    omega
  rw [E] at R
  have LT : orbit (2+2^2*a) 2=X a := by
    rw [(cylinder 2 2 a).1]
    simp only [show orbit 2 2=2 by decide,show oddCount 2 2=1 by decide,Nat.pow_one]
    unfold X; omega
  have RT : orbit (26+2^2*(9*a)) 2=Y a := by
    rw [(cylinder 26 2 (9*a)).1]
    simp only [show orbit 26 2=20 by decide,show oddCount 26 2=1 by decide,Nat.pow_one]
    unfold Y; omega
  have L0 := converges_shift (2^q*c-1) q
  have R0 := converges_shift (2^q*(9*c)-1) q
  have L1 := converges_shift (2+2^2*a) 2
  have R1 := converges_shift (26+2^2*(9*a)) 2
  rw [L] at L0
  rw [R] at R0
  rw [LT] at L1
  rw [RT] at R1
  exact ⟨L0.symm.trans L1.symm,R0.symm.trans R1.symm⟩

/-- The two paid transfers meet after a fixed six-step word. -/
theorem shortCut (t : Nat) :
    (Converges (63+64*t) ↔ Converges (X (242+243*t))) ∧
    575+576*t=X (191+192*t) ∧
    (Converges (Y (191+192*t)) ↔ Converges (Y (242+243*t))) := by
  have L := meet_sound ⟨63,64⟩ 6 ⟨728,729⟩ 0 (by decide +kernel) t
  have R := meet_sound ⟨5177,5184⟩ 6 ⟨6554,6561⟩ 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  change orbit (63+64*t) 6=728+729*t at L
  change orbit (5177+5184*t) 6=6554+6561*t at R
  have LX : 728+729*t=X (242+243*t) := by unfold X; omega
  have RX : 575+576*t=X (191+192*t) := by unfold X; omega
  have RY : 5177+5184*t=Y (191+192*t) := by unfold Y; omega
  have LY : 6554+6561*t=Y (242+243*t) := by unfold Y; omega
  rw [LX] at L
  rw [RY,LY] at R
  have H := converges_shift (63+64*t) 6
  rw [L] at H
  have J := converges_shift (Y (191+192*t)) 6
  rw [R] at J
  exact ⟨H.symm,RX,J.symm⟩

theorem powMargin (q : Nat) (hq : 13≤q) :
    4*6561*2^(q-6)+1≤3^(q+1) := by
  let r := q-13
  have Q : q=r+13 := by unfold r; omega
  have H : 2^r≤3^r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  have M : (4*6561*128+1:Nat)≤4782969 := by decide
  have G := Nat.mul_le_mul H M
  have P : 2^(q-6)=2^r*128 := by
    rw [show q-6=r+7 by omega,Nat.pow_add 2 r 7]
  have S : 3^(q+1)=3^r*4782969 := by
    rw [show q+1=r+14 by omega,Nat.pow_add 3 r 14]
  rw [P,S]
  have pos : 0<2^r := Nat.pow_pos (by decide)
  rw [Nat.mul_add] at G
  simp only [Nat.mul_one] at G
  have E : 4*6561*(2^r*128)=2^r*(4*6561*128) := by ac_rfl
  rw [E]
  omega

/-- Deep ternary sectors admit an exact physical-minimum payment
    in BOTH orientations. No high dyadic height assumption. -/
theorem exclude {a q c : Nat} (hq : 13≤q) (hc : 0<c)
    (eq : 3^q*c=4*a+3) (r : Bool) : ¬Minimal a r := by
  intro LM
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
  have L := Nat.mul_le_mul_right c (powMargin q hq)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc (4*6561)] at L
  have P : 3^(q+1)*c=3*(3^q*c) := by rw [Nat.pow_succ,Nat.mul_comm (3^q) 3,Nat.mul_assoc]
  rw [P,eq] at L
  change 4*6561*k+c≤3*(4*a+3) at L
  have Xlim : 6561*k≤X a := by unfold X; omega
  have Y1 : Y (242+243*t)<X a := by unfold Y; omega
  have Y2 : Y (191+192*t)<X a := by unfold Y; omega
  have V1 : Y (242+243*t)<value a r := by
    cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y] at *
    all_goals omega
  have V2 : Y (191+192*t)<value a r := by
    cases r <;> simp only [value,Bool.false_eq_true,if_false,if_true,X,Y] at *
    all_goals omega
  have U1 : X (242+243*t)<value a r := by unfold X Y at *; omega
  have U2 : X (191+192*t)<value a r := by unfold X Y at *; omega
  have B1 : Converges (X (242+243*t)) ↔ Converges (Y (242+243*t)) :=
    ⟨payForward LM V1,payReverse LM U1⟩
  have B2 : Converges (X (191+192*t)) ↔ Converges (Y (191+192*t)) :=
    ⟨payForward LM V2,payReverse LM U2⟩
  obtain ⟨S1,S2,S3⟩ := shortCut t
  have bridge : Converges (63+64*t) ↔ Converges (575+576*t) :=
    S1.trans (B1.trans (S3.symm.trans (B2.symm.trans (by rw [S2]))))
  obtain ⟨A,B⟩ := smallPair hc eq
  have P1 : 2^q*c-1=63+64*t := by omega
  have P2 : 2^q*(9*c)-1=575+576*t := by
    rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W]
    omega
  rw [P1] at A
  rw [P2] at B
  have E := A.symm.trans (bridge.trans B)
  have D := LM.1
  cases r
  · exact D.2 (E.mp D.1)
  · exact D.2 (E.mpr D.1)
end ShadowOrientedTernaryDeepCut
