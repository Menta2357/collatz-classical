import Front4bB8Integration

namespace CollatzCharacterBridge.Front4bB112Twos

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open Front4bB8Debt (Admitted)
open Front4bB8Weak (Outcome consumeUnderThree)
open A2LongDosePhysicalWordBridge (twos_segment_of_word twos_ledger_of_word)

set_option maxHeartbeats 800000

private theorem falling {L k i : Nat} (run : Twos L k) (within : i≤k) :
    orbit L k≤orbit L i := by
  induction k with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    by_cases last : i=k+1
    · rw [last]
      exact Nat.le_refl _
    · have prev := ih (fun t ht => run t (by omega)) (by omega)
      have edge := run k (by omega)
      have live : 0<orbit L (k+1) := step_pos _
      omega

/-- After at least four doses and a real one, a high L returns to the low
    mod-nine domain with strict reduction relative to L. -/
theorem afterFourTwosOne {N L Q j S B k : Nat} (large : 4831≤N)
    (above : N≤L) (width : L<14*N) (odd : L%2=1) (origin : Segment N L j S B)
    (run : Twos L (k+4)) (one : Segment (orbit L (k+4)) Q 1 1 1)
    (qp : 0<Q) (qo : Q%2=1) : A2CertifiedLanding.Descended N ∨
      (Admitted N Q ∧ Q-N<L-N ∧
        Segment N Q (j+(k+4)+1) (S+2*(k+4)+1)
          (3*(3^(k+4)*B+2^S*(4^(k+4)-3^(k+4)))+2^(S+2*(k+4)))) := by
  have four : Twos L 4 := fun i hi => run i (by omega)
  have bound : 256*orbit L 4=81*L+175 := twos_ledger_of_word four
  have contract := falling run (by omega : 4≤k+4)
  have endBook : 2*Q=3*orbit L (k+4)+1 := one.book
  have estimate : 512*Q≤243*L+781 := by omega
  have release : Q<L := by omega
  have affordable : Q<8*N := by omega
  have endTwo := run (k+3) (by omega)
  rw [show k+3+1=k+4 by omega] at endTwo
  have phase : orbit L (k+4)%3=1 := by omega
  have qPhase : Q%9=2 := by omega
  have ledger := compose (compose origin (twos_segment_of_word (by omega : 0<L) odd run)) one
  simp only [Nat.pow_one,Nat.mul_one] at ledger
  by_cases below : Q<N
  · exact Or.inl ⟨Q,_,_,_,qp,qo,below,ledger⟩
  · exact Or.inr ⟨⟨by omega,affordable,qo,qPhase⟩,by omega,ledger⟩

/-- A strong break after enough doses enters the three-N consumer.
    At exponent three two doses suffice; otherwise one dose suffices. -/
theorem afterStrongBreak {N L Q j S B k a : Nat} (large : 4831≤N)
    (above : N≤L) (width : L<14*N) (odd : L%2=1) (origin : Segment N L j S B)
    (run : Twos L k) (tail : Segment (orbit L k) Q 1 a 1)
    (threshold : (1≤k ∧ 4≤a) ∨ (2≤k ∧ 3≤a))
    (qp : 0<Q) (qo : Q%2=1) : Outcome N L := by
  have fact : 2^a*Q=3*orbit L k+1 := tail.book
  have qHeight : Q<L ∧ Q<3*N := by
    rcases threshold with ⟨hk,ha⟩|⟨hk,ha⟩
    · have two : Twos L 1 := fun i hi => run i (by omega)
      have byOne : 4*orbit L 1=3*L+1 := twos_ledger_of_word two
      have contract := falling run hk
      have power : 16≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha
      have price := Nat.mul_le_mul_right Q power
      rw [fact] at price
      have estimate : 64*Q≤9*L+7 := by omega
      exact ⟨by omega,by omega⟩
    · have two : Twos L 2 := fun i hi => run i (by omega)
      have byTwo : 16*orbit L 2=9*L+7 := twos_ledger_of_word two
      have contract := falling run hk
      have power : 8≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha
      have price := Nat.mul_le_mul_right Q power
      rw [fact] at price
      have estimate : 128*Q≤27*L+37 := by omega
      exact ⟨by omega,by omega⟩
  exact consumeUnderThree (by omega) qHeight.1 qHeight.2 qp qo
    (compose (compose origin (twos_segment_of_word (by omega : 0<L) odd run)) tail)

#print axioms afterFourTwosOne
#print axioms afterStrongBreak

end CollatzCharacterBridge.Front4bB112Twos
