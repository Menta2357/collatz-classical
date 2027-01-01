import Q81HardActivation
import P5D1Structure

namespace CollatzCharacterBridge.Q81MaximalPairs

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def bill (r : Nat) : Nat := 7*(9^r-8^r)

/-- The physical (2,1) bank preserves the coordinate shifted by seven.
This version works even when the remaining cofactor is small. -/
theorem pair_bank {Z r c q : Nat} (live : 0<Z)
    (factor : Z+7=2^(3*r+c+1)*q) :
    let W := 2^(c+1)*9^r*q-7
    Z≤W ∧ 8^r*(W+7)=9^r*(Z+7) ∧ Segment Z W (2*r) (3*r) (bill r) := by
  let W := 2^(c+1)*9^r*q-7
  have qPos : 0<q := by
    by_cases zero : q=0
    · simp [zero] at factor
    · omega
  have scale : 2^(3*r+c+1)=8^r*2^(c+1) := by
    rw [show 3*r+c+1=3*r+(c+1) by omega,Nat.pow_add,Nat.pow_mul]
  have stateBound : Z+7≤2^(c+1)*9^r*q := by
    rw [factor,scale,show 2^(c+1)*9^r*q=(9^r*2^(c+1))*q by ac_rfl]
    exact Nat.mul_le_mul_right q (Nat.mul_le_mul_right (2^(c+1))
      (Nat.pow_le_pow_left (by decide : (8:Nat)≤9) r))
  have wBook : W+7=2^(c+1)*9^r*q := by dsimp only [W]; omega
  have shift : 8^r*(W+7)=9^r*(Z+7) := by rw [wBook,factor,scale]; ac_rfl
  have initial : 2^(3*r+c+1)*q-7=Z := by omega
  have physical := P5D1Structure.negative_pair_prefix r c q qPos
  rw [initial] at physical
  have affine := P5D1Structure.shifted_book Z W (8^r) (9^r) shift
    (Nat.pow_le_pow_left (by decide : (8:Nat)≤9) r)
  have f : 2^(3*r)=8^r := by rw [Nat.pow_mul]
  have g : 3^(2*r)=9^r := by rw [Nat.pow_mul]
  exact ⟨by omega,shift,⟨physical,by rw [f,g]; exact affine⟩⟩

/-- At the end of a maximal bank the next physical branch is forced
by the two remaining bits of the exponent of two in W+7. -/
def Exit (W : Nat) : Prop :=
  (W%4=3 ∧ Segment W (step W) 1 1 1) ∨
  (W%8=5 ∧ ∃ a, 3≤a ∧ Segment W (step W) 1 a 1) ∨
  (W%16=1 ∧ Segment W (step W) 1 2 1 ∧
    ∃ b, 2≤b ∧ Segment (step W) (step (step W)) 1 b 1)

private theorem next (W : Nat) (live : 0<W) (odd : W%2=1) :
    ∃ a, 1≤a ∧ Segment W (step W) 1 a 1 :=
  Q81HighConsumers.physical_next W live odd

private theorem residue_exit {W c q : Nat} (live : 0<W) (oddW : W%2=1)
    (small : c≤2) (odd : q%2=1) (book : W+7=2^(c+1)*q) : Exit W := by
  obtain ⟨a,pos,last⟩ := next W live oddW
  have factor := last.book
  have endOdd := step_odd W
  have residues : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases residues with zero|one|two
  · subst c
    have phase : W%4=3 := by omega
    have only : a=1 := by
      by_cases strong : 2≤a
      · have d : 4∣(2:Nat)^a := Nat.pow_dvd_pow 2 strong
        have m : (2^a*step W)%4=0 := Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans d (Nat.dvd_mul_right _ _))
        rw [factor] at m
        omega
      · omega
    rw [only] at last
    exact Or.inl ⟨phase,last⟩
  · subst c
    have phase : W%8=5 := by omega
    have strong : 3≤a := by
      by_cases eq : a=1
      · rw [eq] at factor
        omega
      by_cases eq : a=2
      · rw [eq] at factor
        omega
      omega
    exact Or.inr (Or.inl ⟨phase,a,strong,last⟩)
  · subst c
    have phase : W%16=1 := by omega
    have only : a=2 := by
      by_cases strong : 3≤a
      · have d : 8∣(2:Nat)^a := Nat.pow_dvd_pow 2 strong
        have m : (2^a*step W)%8=0 := Nat.mod_eq_zero_of_dvd
          (Nat.dvd_trans d (Nat.dvd_mul_right _ _))
        rw [factor] at m
        omega
      by_cases oneStep : a=1
      · rw [oneStep] at factor
        omega
      omega
    rw [only] at last factor
    have nextPhase : step W%4=1 := by omega
    obtain ⟨b,blive,edge⟩ := next (step W) (step_pos _) endOdd
    have endTwoOdd := step_odd (step W)
    have bLower : 2≤b := by
      by_cases eq : b=1
      · have eqB := edge.book
        rw [eq] at eqB
        omega
      omega
    exact Or.inr (Or.inr ⟨phase,last,b,bLower,edge⟩)

/-- Each fixed odd entry has a finite maximal (2,1) bank. No bound on
the geometric height of the landing is assumed. The proof returns the
physical segment, its exact bill, and the next actual exit. -/
theorem maximal_pairs {N Z j S B : Nat} (origin : Segment N Z j S B)
    (live : 0<Z) (odd : Z%2=1) :
    ∃ r c q W, c≤2 ∧ q%2=1 ∧ Z≤W ∧
      Z+7=2^(3*r+c+1)*q ∧ W+7=2^(c+1)*9^r*q ∧ W%16≠9 ∧
      Segment Z W (2*r) (3*r) (bill r) ∧
      Segment N W (j+2*r) (S+3*r) (3^(2*r)*B+2^S*bill r) ∧ Exit W := by
  obtain ⟨s,sPos,original⟩ := P5D1Structure.even_numerator_factor (Z+7) (by omega) (by omega)
  let r := (s-1)/3
  let c := (s-1)%3
  let q := oddPart (Z+7)
  have cSmall : c≤2 := by dsimp only [c]; omega
  have qOdd : q%2=1 := (oddPart_pos_and_odd (Z+7) (by omega)).2
  have decomp : s=3*r+c+1 := by dsimp only [r,c]; omega
  rw [decomp] at original
  obtain ⟨larger,shift,tail⟩ := pair_bank (r:=r) (c:=c) (q:=q) live original
  let W := 2^(c+1)*9^r*q-7
  have form : W+7=2^(c+1)*9^r*q := by
    have large : Z≤W := larger
    dsimp only [W] at large ⊢
    omega
  have powerOdd : 9^r%2=1 := by
    induction r with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  have endCofactor : (9^r*q)%2=1 := by rw [Nat.mul_mod,powerOdd,qOdd]
  have endBook : W+7=2^(c+1)*(9^r*q) := by rw [form,Nat.mul_assoc]
  have even : 2∣(2:Nat)^(c+1) := Nat.pow_dvd_pow 2 (show 1≤c+1 by omega)
  have endParity : W%2=1 := by
    have d : 2∣W+7 := by
      rw [endBook]
      exact Nat.dvd_trans even (Nat.dvd_mul_right _ _)
    have mod0 := Nat.mod_eq_zero_of_dvd d
    omega
  refine ⟨r,c,q,W,cSmall,qOdd,larger,original,form,
    P5D1Structure.no_more_pair cSmall endCofactor endBook,tail,compose origin tail,?_⟩
  exact residue_exit (by omega) endParity cSmall endCofactor endBook

end CollatzCharacterBridge.Q81MaximalPairs
