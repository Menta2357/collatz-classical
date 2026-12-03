import Front4bAfterTwoStrong
import Front4bB8Weak

namespace CollatzCharacterBridge.Front4bAfterTwoTails

open StagedCylinder (Segment compose)
open A2CertifiedLanding (Landing reduce_window_certified)
open Front4bB8Debt (Admitted)

private theorem boundedStep {X Q a lower : Nat} (last : Segment X Q 1 a 1)
    (bound : lower≤a) : 2^lower*Q≤3*X+1 := by
  have power : (2:Nat)^lower≤2^a :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound
  have h := Nat.mul_le_mul_right Q power
  exact last.book ▸ h

private theorem endBits {X Q a : Nat} (last : Segment X Q 1 a 1) : 0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint last.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem stopInA2 {N Q j S k D C : Nat} (seed : 32≤N)
    (origin : Segment N Q k D C) (bits : 0<Q ∧ Q%2=1) (width : Q<2*N+1)
    (later : j<k) (clock : S≤D) :
    ∃ R k' D' C' : Nat, j<k' ∧ S≤D' ∧ Segment N R k' D' C' ∧
      ((R<2*N+1 ∧ Landing N R) ∨ Admitted N R) :=
  ⟨Q,k,D,C,later,clock,origin,Or.inl ⟨width,
    reduce_window_certified (by omega) origin bits.1 bits.2 width⟩⟩

/-- Physical `(3,a)` with `a≥3`. The terminal for `a=3` has B8 phase,
and the stronger values already reach the A2 window. -/
theorem afterThree {N Z X Q j S B a : Nat} (seed : 32≤N)
    (history : Segment N Z j S B) (price : Z<24*N+13)
    (first : Segment Z X 1 3 1) (last : Segment X Q 1 a 1) (high : 3≤a) :
    Segment N Q (j+2) (S+(3+a)) (9*B+2^S*11) ∧
      ∃ R k D C : Nat, j<k ∧ S≤D ∧ Segment N R k D C ∧
        ((R<2*N+1 ∧ Landing N R) ∨ Admitted N R) := by
  have tail : Segment Z Q 2 (3+a) 11 := compose first last
  have original := compose history tail
  have bits := endBits last
  have start : 8*X=3*Z+1 := first.book
  refine ⟨original,?_⟩
  by_cases three : a=3
  · subst a
    have raw : 8*Q=3*X+1 := last.book
    have book : 64*Q=9*Z+11 := by omega
    by_cases inside : Q<2*N+1
    · exact stopInA2 seed original bits inside (by omega) (by omega)
    · have phase : Q%9=2 := by omega
      exact ⟨Q,_,_,_,by omega,by omega,original,Or.inr ⟨by omega,by omega,bits.2,phase⟩⟩
  · have raw : 16*Q≤3*X+1 := boundedStep last (by omega : 4≤a)
    have upper : 128*Q≤9*Z+11 := by omega
    exact stopInA2 seed original bits (by omega) (by omega) (by omega)

/-- Physical `(2,a)` with `a≥4`. At `a=4` the even consumer can
continue physically, so the final certified clock can exceed the two steps. -/
theorem afterTwo {N Z X Q j S B a : Nat} (seed : 32≤N)
    (history : Segment N Z j S B) (price : Z<24*N+13)
    (first : Segment Z X 1 2 1) (last : Segment X Q 1 a 1) (high : 4≤a) :
    Segment N Q (j+2) (S+(2+a)) (9*B+2^S*7) ∧
      ∃ R k D C : Nat, j<k ∧ S≤D ∧ Segment N R k D C ∧
        ((R<2*N+1 ∧ Landing N R) ∨ Admitted N R) := by
  have tail : Segment Z Q 2 (2+a) 7 := compose first last
  have original := compose history tail
  have bits := endBits last
  have start : 4*X=3*Z+1 := first.book
  refine ⟨original,?_⟩
  by_cases four : a=4
  · subst a
    have raw : 16*Q=3*X+1 := last.book
    have book : 64*Q=9*Z+7 := by omega
    have phase : Q%3=1 := by omega
    have bound : 128*Q≤648*N+389 := by omega
    obtain ⟨R,k,D,C,later,clock,origin,landed⟩ :=
      Front4bAfterTwoStrong.land_after_even seed original bits.1 bits.2 phase bound
    exact ⟨R,k,D,C,by omega,by omega,origin,landed⟩
  · have raw : 32*Q≤3*X+1 := boundedStep last (by omega : 5≤a)
    have upper : 128*Q≤9*Z+7 := by omega
    exact stopInA2 seed original bits (by omega) (by omega) (by omega)

/-- Physical `(1,a)` with `a≥6` reaches the A2 window in two steps. -/
theorem afterOne {N Z X Q j S B a : Nat} (seed : 32≤N)
    (history : Segment N Z j S B) (price : Z<24*N+13)
    (first : Segment Z X 1 1 1) (last : Segment X Q 1 a 1) (high : 6≤a) :
    Segment N Q (j+2) (S+(1+a)) (9*B+2^S*5) ∧
      Q<2*N+1 ∧ Landing N Q := by
  have tail : Segment Z Q 2 (1+a) 5 := compose first last
  have original := compose history tail
  have bits := endBits last
  have start : 2*X=3*Z+1 := first.book
  have raw : 64*Q≤3*X+1 := boundedStep last high
  have upper : 128*Q≤9*Z+5 := by omega
  have inside : Q<2*N+1 := by omega
  exact ⟨original,inside,reduce_window_certified (by omega) original bits.1 bits.2 inside⟩

/-- Physical `(3,2,a)` with `a≥3` enters the three-N consumer below
the original pivot, with both clocks explicit in the composed history. -/
theorem afterThreeTwo {N P Z X Y Q j S B a : Nat} (seed : 32≤N) (pivot : 8*N<P)
    (history : Segment N Z j S B) (price : Z<24*N+13)
    (first : Segment Z X 1 3 1) (second : Segment X Y 1 2 1)
    (last : Segment Y Q 1 a 1) (high : 3≤a) :
    Segment N Q (j+3) (S+(5+a)) (27*B+2^S*65) ∧
      Q<P ∧ Q<3*N ∧ Front4bB8Weak.Outcome N P := by
  have pair : Segment Z Y 2 5 11 := compose first second
  have tail : Segment Z Q 3 (5+a) 65 := compose pair last
  have original := compose history tail
  have bits := endBits last
  have start : 32*Y=9*Z+11 := pair.book
  have raw : 8*Q≤3*Y+1 := boundedStep last high
  have upper : 256*Q≤27*Z+65 := by omega
  have width : Q<3*N := by omega
  have below : Q<P := by omega
  exact ⟨original,below,width,
    Front4bB8Weak.consumeUnderThree seed below width bits.1 bits.2 original⟩

end CollatzCharacterBridge.Front4bAfterTwoTails
