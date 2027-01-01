import ShadowOrientedDualHistoricalFamilies
import ShadowOrientedTernaryExternalPrice
namespace ShadowOrientedDualDeepForwardV2
open ShadowOrientedTernaryDeepCut ShadowOrientedTernaryDeepCutSharp
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedPrice43DualDiscount
set_option maxHeartbeats 1500000

theorem lower (a : Nat) (r : Bool) : 3*value a r≤ShadowOrientedPrice43DualDiscount.score a r := by
  cases r
  · unfold ShadowOrientedPrice43DualDiscount.score value; simp only [Bool.false_eq_true,if_false]; split <;> omega
  · unfold ShadowOrientedPrice43DualDiscount.score value; simp only [if_true]; split <;> omega

/-- Two old physical payments preserved even at discounted forward origins
once q≥7. Uses only worst-case 4/3 prices. -/
theorem exclude {a q c : Nat} (hc : 0<c) (eq : 3^q*c=4*a+3)
    (q7 : 7≤q) : ¬WMin a false := by
  intro LM
  have q6 : 6≤q := by omega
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
  obtain ⟨S1,S2,S3⟩ := ShadowOrientedTernaryDeepCutOpt.shortCut t
  obtain ⟨L,R⟩ := smallPair hc eq
  have P1 : 2^q*c-1=63+64*t := by omega
  have P2 : 2^q*(9*c)-1=575+576*t := by
    rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W]
    omega
  rw [P1] at L
  rw [P2] at R
  have G := Nat.mul_le_mul_right c
    (scaledMargin (q:=q) (b:=7) (A:=17496) (B:=81) q7 (by decide) (by decide))
  rw [Nat.mul_assoc (4*17496),Nat.mul_assoc 81,eq] at G
  change 4*17496*k≤81*(4*a+3) at G
  have P := lower a false
  change 3*Y a≤ShadowOrientedPrice43DualDiscount.score a false at P
  have H1 := upper (161+162*t) false
  change ShadowOrientedPrice43DualDiscount.score (161+162*t) false≤4*Y (161+162*t) at H1
  have H2 := upper (127+128*t) true
  change ShadowOrientedPrice43DualDiscount.score (127+128*t) true≤4*X (127+128*t) at H2
  have Y1 : ShadowOrientedPrice43DualDiscount.score (161+162*t) false<ShadowOrientedPrice43DualDiscount.score a false := by
    unfold Y at H1 P; omega
  have X2 : ShadowOrientedPrice43DualDiscount.score (127+128*t) true<ShadowOrientedPrice43DualDiscount.score a false := by
    unfold X at H2; unfold Y at P; omega
  have B := LM.1
  have C1 := S1.mp (L.mpr B.1)
  have C2 := payF LM Y1 C1
  have C3 := payR LM X2 (S3.mpr C2)
  exact B.2 (R.mp (S2.mpr C3))

theorem onePayMargin {q : Nat} (hq : 2≤q) : 128*2^q≤81*3^q := by
  let k:=q-2
  have E : q=2+k := by unfold k; omega
  have H : 2^k≤3^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  have P : 128*2^q=512*2^k := by
    rw [E,Nat.pow_add,show (2:Nat)^2=4 by decide,←Nat.mul_assoc]
  have Q : 81*3^q=729*3^k := by
    rw [E,Nat.pow_add,show (3:Nat)^2=9 by decide,←Nat.mul_assoc]
  rw [P,Q]
  exact Nat.mul_le_mul (by decide) H

/-- One-source circuit also survives at every discounted forward origin
with q≥2 and the authentic phase. -/
theorem onePay {a q c : Nat} (hq : 2≤q) (hc : 0<c)
    (eq : 3^q*c=4*a+3) (phase : (2^q*c)%3=2) : ¬WMin a false := by
  intro LM
  obtain ⟨j,XJ,_,A,B⟩ := ShadowOrientedTernaryExternalPrice.onePaySource (by omega) hc eq phase
  have H:=Nat.mul_le_mul_right c (onePayMargin hq)
  rw [Nat.mul_assoc 128,Nat.mul_assoc 81,eq] at H
  have L := lower a false
  change 3*Y a≤ShadowOrientedPrice43DualDiscount.score a false at L
  have U:=upper j true
  change ShadowOrientedPrice43DualDiscount.score j true≤4*X j at U
  rw [XJ] at U
  unfold Y at L
  have price : ShadowOrientedPrice43DualDiscount.score j true<ShadowOrientedPrice43DualDiscount.score a false := by omega
  exact LM.1.2 (A.mp (payR LM price (B.mpr LM.1.1)))
end ShadowOrientedDualDeepForwardV2
