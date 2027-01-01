import ShadowOrientedNarrowCycleLowPhase
namespace ShadowOrientedNarrowCycleExternal
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedHeightLadder (peel4 samePair)
set_option maxHeartbeats 1500000

theorem onePayUnder {o : Nat} {r : Bool} (LM : WMin o r)
    {a q c : Nat} (hq : 1≤q) (hc : 0<c)
    (eq : 3^q*c=4*a+3) (phase : (2^q*c)%3=2)
    (budget : 4*(8*(2^q*c)-2)<ShadowOrientedPrice43NarrowDual.score o r) :
    Converges (X a) → Converges (Y a) := by
  obtain ⟨j,J,_,A,B⟩:=ShadowOrientedTernaryExternalPrice.onePaySource hq hc eq phase
  have H:=upper j true
  change ShadowOrientedPrice43NarrowDual.score j true≤4*X j at H
  rw [J] at H
  intro good
  exact A.mp (payR LM (Nat.lt_of_le_of_lt H budget) (B.mpr good))

private theorem ratio (q : Nat) (hq : 1≤q) : 3*2^q≤2*3^q := by
  let k:=q-1
  have E : q=1+k := by unfold k; omega
  have H : 2^k≤3^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ,Nat.pow_succ]; omega
  have A : 3*2^q=6*2^k := by rw [E,Nat.pow_add,show (2:Nat)^1=2 by decide,←Nat.mul_assoc]
  have B : 2*3^q=6*3^k := by rw [E,Nat.pow_add,show (3:Nat)^1=3 by decide,←Nat.mul_assoc]
  rw [A,B]
  exact Nat.mul_le_mul_left 6 H

theorem lowerF (a : Nat) : 3*Y a≤ShadowOrientedPrice43NarrowDual.score a false := by
  unfold ShadowOrientedPrice43NarrowDual.score
  simp only [Bool.false_eq_true,if_false]
  split <;> omega

/-- External payment replaces the circular source in phase 1 for z≡2 mod3.
Full-price origins pay b directly. Discounted origins can instead pay b
through its own authentic one-pay phase, at the actual original budget. -/
theorem exclude {a h c : Nat} (hc : 0<c)
    (origin : a+1=9*(2^h*c)) (ternary : (2^h*c)%3=2)
    (phase : (3^(h+3)*c)%4=1 ∨ (3^(h+3)*c)%4=3)
    (payable : ShadowOrientedPrice43NarrowDual.score a false=4*Y a ∨
      ∃ q d : Nat, 1≤q ∧ 0<d ∧ 3^q*d=4*(8*(2^h*c)-1)+3 ∧ (2^q*d)%3=2) :
    ¬WMin a false := by
  intro LM
  let z:=2^h*c
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  change a+1=9*z at origin
  let b:=8*z-1
  have bl : b<a := by unfold b; omega
  have XA : X a=27*z-1 := by unfold X; omega
  have XB : X b=24*z-1 := by unfold X b; omega
  have YA : Y a=243*z-7 := by unfold Y; omega
  have YB : Y b=216*z-7 := by unfold Y b; omega
  let U:=3^(h+3)*c
  have XA' : X a=2^h*(27*c)-1 := by
    rw [XA]; unfold z; rw [show 27*(2^h*c)=2^h*(27*c) by ac_rfl]
  have XB' : X b=2^(h+3)*(3*c)-1 := by
    rw [XB]; unfold z; rw [Nat.pow_add,show (2:Nat)^3=8 by decide,show (24:Nat)=8*3 by decide]; ac_rfl
  have A := (Base0Direct27.oddPrefix h (27*c) (by omega)).1
  have B := (Base0Direct27.oddPrefix (h+3) (3*c) (by omega)).1
  rw [←XA',show 3^h*(27*c)=U by unfold U; rw [Nat.pow_add,show (3:Nat)^3=27 by decide,Nat.mul_assoc]] at A
  rw [←XB',show 3^(h+3)*(3*c)=3*U by unfold U; ac_rfl] at B
  have Aeq := converges_shift (X a) h
  have Beq := converges_shift (X b) (h+3)
  rw [A] at Aeq
  rw [B] at Beq
  have C : orbit (Y b) 3=Y a := by
    have E := ShadowOrientedPhase1SameShadow.cycleStep (z:=27*z) (Nat.mul_pos (by decide) zp)
    rw [show 8*(27*z)-7=Y b by rw [YB]; omega,
      show 9*(27*z)-7=Y a by rw [YA]; omega] at E
    exact E
  have Cshift := converges_shift (Y b) 3
  rw [C] at Cshift
  have L := lowerF a
  change U%4=1 ∨ U%4=3 at phase
  change z%3=2 at ternary
  have goodB : Converges (X b) := by
    have goodU := Aeq.mpr LM.1.1
    rcases phase with p|p
    · have U3 : U%3=0 := by
        unfold U
        rw [show h+3=(h+2)+1 by omega,Nat.pow_succ,show 3^(h+2)*3*c=3*(3^(h+2)*c) by ac_rfl]
        simp
      let m:=U/4
      have M : U=4*m+1 := by unfold m; omega
      let i:=(m-2)/3
      have I : m=3*i+2 := by unfold i; omega
      have Q : 3^(h+2)*c=4*i+3 := by
        have E : U=3*(3^(h+2)*c) := by unfold U; rw [show h+3=(h+2)+1 by omega,Nat.pow_succ]; ac_rfl
        omega
      have X0 : U-1=4*X i := by unfold X; omega
      have Y0 : 9*U-1=4*Y i := by unfold Y; omega
      have G := samePair (u:=3*U) (by omega)
      rw [show 3*(3*U)=9*U by omega,Y0] at G
      have W : 2^(h+2)*c=4*z := by unfold z; rw [Nat.pow_add,show (2:Nat)^2=4 by decide]; ac_rfl
      have P : (2^(h+2)*c)%3=2 := by rw [W]; omega
      have Bprice : 4*(8*(2^(h+2)*c)-2)<ShadowOrientedPrice43NarrowDual.score a false := by
        rw [W]; omega
      rw [X0] at goodU
      have goodI := (peel4 _).mp goodU
      have goodY := onePayUnder LM (show 1≤h+2 by omega) hc Q P Bprice goodI
      exact Beq.mp (G.mpr ((peel4 _).mpr goodY))
    · exact Beq.mp ((samePair (u:=U) p).mp goodU)
  have goodYB : Converges (Y b) := by
    rcases payable with full|⟨q,d,hq,hd,E,P⟩
    · have H := upper b false
      change ShadowOrientedPrice43NarrowDual.score b false≤4*Y b at H
      have lt : ShadowOrientedPrice43NarrowDual.score b false<ShadowOrientedPrice43NarrowDual.score a false := by
        rw [full]; unfold Y at H ⊢; omega
      exact payF LM lt goodB
    · change 3^q*d=4*b+3 at E
      have H := Nat.mul_le_mul_right d (ratio q hq)
      rw [Nat.mul_assoc 3,Nat.mul_assoc 2,E] at H
      have lt : 4*(8*(2^q*d)-2)<ShadowOrientedPrice43NarrowDual.score a false := by
        unfold b at H; omega
      exact onePayUnder LM hq hd E P lt goodB
  exact LM.1.2 (Cshift.mpr goodYB)
end ShadowOrientedNarrowCycleExternal
