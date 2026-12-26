import ShadowOrientedLexTiedAll
import ShadowOrientedNarrowResidualV2
namespace ShadowOrientedLexNarrowReverse
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedRegionLexMinimum
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem reverseQ {a q c : Nat} (LM : LMin a true) (E : 4*a+3=3^q*c) : q≤1 := by
  apply Classical.byContradiction
  intro hn
  have P : 3^q=9*3^(q-2) := by
    calc
      _=3^(2+(q-2)) := congrArg (fun x : Nat => 3^x) (by omega)
      _= _ := by rw [Nat.pow_add,show (3:Nat)^2=9 by decide]
  rw [P,Nat.mul_assoc] at E
  have F : a%9=6 := by omega
  exact ShadowOrientedLexTiedAll.excludeResidue F LM

theorem budget7 (t : Nat) : 68*2^(7+t+1)+3≤9*3^(7+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 7+(t+1)+1=(7+t+1)+1 by omega, Nat.pow_succ,
        show 7+(t+1)=(7+t)+1 by omega,Nat.pow_succ]
    omega

/-- Separate valuation, of a+1 rather than 4a+3. This physical source
    is in the proved region, even under the discounted reverse score. -/
theorem inverseHigh {a k c : Nat} (hk : 7≤k) (hc : 0<c)
    (E : a+1=3^k*c) : ¬WMin a true := by
  intro LM
  have B := budget7 (k-7)
  rw [show 7+(k-7)=k by omega] at B
  have BC := Nat.mul_le_mul_right c B
  have S : 3*X a≤ShadowOrientedPrice43NarrowDual.score a true := by
    unfold ShadowOrientedPrice43NarrowDual.score; simp only [if_true]; split <;> omega
  have EX : X a=3^(k+1)*c-1 := by
    rw [Nat.pow_succ,show 3^k*3*c=3*(3^k*c) by ac_rfl,←E]
    unfold X
    omega
  have PS : 0<2^(k+1)*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  have C : 68*(2^(k+1)*c-1+1)≤ShadowOrientedPrice43NarrowDual.score a true := by
    simp only [Nat.add_mul, Nat.mul_assoc] at BC
    rw [show 9*(3^k*c)=3*(3^(k+1)*c) by rw [Nat.pow_succ,show (9:Nat)=3*3 by decide]; ac_rfl] at BC
    have HX : 0<3^(k+1)*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    omega
  have pos : 0<2^(k+1)*c-1 := by
    have H : 1≤2^k := by have := Nat.pow_pos (a:=2) (n:=k) (by decide : 0<2); omega
    rw [Nat.pow_succ] at PS ⊢
    have E1 := Nat.mul_le_mul_right c H
    simp only [Nat.one_mul] at E1
    rw [show 2^k*2*c=2*(2^k*c) by ac_rfl]
    omega
  have R := ShadowOrientedRegion68V2.region LM pos C
  have T := (Base0Direct27.oddPrefix (k+1) c hc).1
  have V := (converges_shift (2^(k+1)*c-1) (k+1)).mpr R
  rw [T,←EX] at V
  exact LM.1.2 V

end ShadowOrientedLexNarrowReverse
