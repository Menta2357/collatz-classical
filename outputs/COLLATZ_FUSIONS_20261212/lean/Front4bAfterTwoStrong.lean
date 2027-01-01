import Front4bR78
import Front4bB8Debt

namespace CollatzCharacterBridge.Front4bAfterTwoStrong

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Descended Landing PaidMeeting)
open Front4bB8Debt (Admitted)

/-- From the physical phase (1,1,2), the same height bound pays for
valuation five, gives the A2 window at six, and forces descent at seven. -/
theorem afterTwo {N E Z Q j S B b : Nat} (seed : 1<N)
    (history : Segment N E j S B) (phase : Segment E Z 3 4 19)
    (last : Segment Z Q 1 b 1) (price : Z<24*N+13) :
    Segment N Q (j+4) (S+4+b) (81*B+2^S*73) ∧
      (b=5 → PaidMeeting N) ∧
      (6≤b → Q<2*N+1 ∧ Landing N Q) ∧
      (7≤b → Descended N) := by
  have tail : Segment E Q 4 (4+b) 73 := compose phase last
  have original : Segment N Q (j+4) (S+4+b) (81*B+2^S*73) := by
    simpa only [Nat.add_assoc] using compose history tail
  have book : 2^b*Q=3*Z+1 := last.book
  have endpoint := A2Header.physical_endpoint last.physical
  have qp : 0<Q := endpoint ▸ step_pos Z
  have qo : Q%2=1 := endpoint ▸ step_odd Z
  refine ⟨original,?_,?_,?_⟩
  · intro five
    subst b
    exact (Front4bR78.captureAtFive history phase last price).2.2.2.2.2
  · intro six
    have pow : (64:Nat)≤2^b :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) six
    have bound := Nat.mul_le_mul_right Q pow
    rw [book] at bound
    have inside : Q<2*N+1 := by omega
    exact ⟨inside,A2CertifiedLanding.reduce_window_certified seed original qp qo inside⟩
  · intro seven
    have pow : (128:Nat)≤2^b :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) seven
    have bound := Nat.mul_le_mul_right Q pow
    rw [book] at bound
    exact ⟨Q,_,_,_,qp,qo,by omega,original⟩

/-- An even-phase checkpoint within this height bound reaches A2 or B8.
Every further valuation two preserves the phase and decreases the state.
The recursion ends at the first other valuation or an earlier A2 landing. -/
theorem land_after_even {N X j S B : Nat} (seed : 32≤N)
    (history : Segment N X j S B) (positive : 0<X) (odd : X%2=1)
    (phase : X%3=1) (width : 128*X≤648*N+389) :
    ∃ Q k D C : Nat, j≤k ∧ S≤D ∧ Segment N Q k D C ∧
      ((Q<2*N+1 ∧ Landing N Q) ∨ Admitted N Q) := by
  have large : 1<N := by omega
  induction X using Nat.strongRecOn generalizing j S B with
  | ind X ih =>
    by_cases inside : X<2*N+1
    · exact ⟨X,j,S,B,Nat.le_refl _,Nat.le_refl _,history,Or.inl ⟨inside,
        A2CertifiedLanding.reduce_window_certified large history positive odd inside⟩⟩
    · let q := step X
      have qp : 0<q := step_pos X
      have qo : q%2=1 := step_odd X
      obtain ⟨a,amin,factor⟩ := P5R3S5.actual_step_factor X odd
      change 3*X+1=2^a*q at factor
      have localStep : Segment X q 1 a 1 :=
        P5R3S5.step_segment X a positive odd amin factor
      have whole := compose history localStep
      by_cases one : a=1
      · rw [one] at factor
        change 3*X+1=2*q at factor
        have belowEight : q<8*N := by omega
        have qPhase : q%9=2 := by omega
        by_cases small : q<N
        · have window : q<2*N+1 := by omega
          exact ⟨q,_,_,_,by omega,by omega,whole,Or.inl ⟨window,
            A2CertifiedLanding.reduce_window_certified large whole qp qo window⟩⟩
        · exact ⟨q,_,_,_,by omega,by omega,whole,Or.inr ⟨by omega,belowEight,qo,qPhase⟩⟩
      · by_cases two : a=2
        · rw [two] at factor
          change 3*X+1=4*q at factor
          have lower : q<X := by omega
          have qPhase : q%3=1 := by omega
          have narrow : 128*q≤648*N+389 :=
            Nat.le_trans (Nat.mul_le_mul_left 128 (Nat.le_of_lt lower)) width
          obtain ⟨R,k,D,C,time,clock,origin,landed⟩ := ih q lower whole qp qo qPhase narrow
          exact ⟨R,k,D,C,by omega,by omega,origin,landed⟩
        · have strength : 3≤a := by omega
          have pow : (8:Nat)≤2^a :=
            Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strength
          have upper := Nat.mul_le_mul_right q pow
          rw [←factor] at upper
          have window : q<2*N+1 := by omega
          exact ⟨q,_,_,_,by omega,by omega,whole,Or.inl ⟨window,
            A2CertifiedLanding.reduce_window_certified large whole qp qo window⟩⟩

/-- A physical valuation four from the same price window enters the
even-phase consumer, so arbitrarily many subsequent twos are permitted. -/
theorem four_afterTwo {N Z X j S B : Nat} (seed : 32≤N)
    (history : Segment N Z j S B) (last : Segment Z X 1 4 1) (price : Z<24*N+13) :
    ∃ Q k D C : Nat, j<k ∧ S≤D ∧ Segment N Q k D C ∧
      ((Q<2*N+1 ∧ Landing N Q) ∨ Admitted N Q) := by
  have book : 16*X=3*Z+1 := last.book
  have endpoint := A2Header.physical_endpoint last.physical
  have xp : 0<X := endpoint ▸ step_pos Z
  have xo : X%2=1 := endpoint ▸ step_odd Z
  have phase : X%3=1 := by omega
  obtain ⟨Q,k,D,C,time,clock,origin,landed⟩ :=
    land_after_even seed (compose history last) xp xo phase (by omega)
  exact ⟨Q,k,D,C,by omega,by omega,origin,landed⟩

/-- Valuation three followed by two physical twos enters the same
consumer, with the original history retained. -/
theorem three_then_twoTwos {N Z X j S B : Nat} (seed : 32≤N)
    (history : Segment N Z j S B) (last : Segment Z X 3 7 65) (price : Z<24*N+13) :
    ∃ Q k D C : Nat, j<k ∧ S≤D ∧ Segment N Q k D C ∧
      ((Q<2*N+1 ∧ Landing N Q) ∨ Admitted N Q) := by
  have book : 128*X=27*Z+65 := last.book
  have bits : 0<X ∧ X%2=1 := by
    rw [←A2Header.physical_endpoint last.physical,show (3:Nat)=2+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  have phase : X%3=1 := by omega
  obtain ⟨Q,k,D,C,time,clock,origin,landed⟩ :=
    land_after_even seed (compose history last) bits.1 bits.2 phase (by omega)
  exact ⟨Q,k,D,C,by omega,by omega,origin,landed⟩

end CollatzCharacterBridge.Front4bAfterTwoStrong
