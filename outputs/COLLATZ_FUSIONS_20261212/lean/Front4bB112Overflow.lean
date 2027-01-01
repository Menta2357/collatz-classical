import Front4bB8B112Reentry
import Front4bB112Twos

namespace CollatzCharacterBridge.Front4bB112Overflow

open A2CertifiedLanding (Descended)
open A2FirstCrossingFusion (Paid)
open A2LongDosePhysicalWordBridge (twos_segment_of_word twos_ledger_of_word)
open A2SecondSwitchWordCompiler (compile_word)
open Front4bB8Debt (Admitted fromStrongCut)
open Front4bB8Weak (Outcome consumeUnderThree)
open StagedCylinder (Segment compose)
open TwosCompression (Twos)

set_option maxHeartbeats 700000

def HighDomain (N J : Nat) : Prop :=
  N≤J ∧ J<15*N ∧ J%8=1 ∧ J%9=4

def overflowCut (L : Nat) : Nat := 15673+17496*(L/16384)

/-- The initial overflowing word realizes the odd cut in the new phase. -/
theorem overflowWord {L : Nat} (phase : L%16384=14673) :
    Segment L (overflowCut L) 7 11 8453 ∧ (overflowCut L)%8=1 := by
  have start : L=14673+16384*(L/16384) := by
    have qr := Nat.mod_add_div L 16384
    rw [phase] at qr
    exact qr.symm
  have book : 2048*overflowCut L=2187*L+8453 := by unfold overflowCut; omega
  have path := compile_word [2,3,1,1,1,1,2] (by omega : 0<L) (by omega : L%2=1)
    (by unfold overflowCut; omega) (by unfold overflowCut; omega)
    (by intro a ha; simp at ha; omega) book
  exact ⟨path,by unfold overflowCut; omega⟩

/-- A physical overflow from the fourteen-N band stays in the widened
    band and keeps the history from the original N. -/
theorem afterOverflow {N L J j S B : Nat} (above : N≤L)
    (height : L<14*N) (phase : J%8=1) (origin : Segment N L j S B)
    (word : Segment L J 7 11 8453) :
    Segment N J (j+7) (S+11) (2187*B+2^S*8453) ∧ L<J ∧ HighDomain N J := by
  have ledger : 2048*J=2187*L+8453 := word.book
  have drop : L<J := by omega
  have upper : J<15*N := by omega
  exact ⟨compose origin word,drop,⟨by omega,upper,phase,by omega⟩⟩

private theorem falling {J k i : Nat} (run : Twos J k) (within : i≤k) :
    orbit J k≤orbit J i := by
  induction k with
  | zero =>
    have same : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    by_cases last : i=k+1
    · rw [last]
      exact Nat.le_refl _
    · have prev := ih (fun t ht => run t (by omega)) (by omega)
      have edge := run k (by omega)
      have live : 0<orbit J (k+1) := step_pos _
      omega

private theorem endpointBits {U Q r s C : Nat} (word : Segment U Q r s C) (live : 0<r) :
    0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint word.physical,show r=(r-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

private theorem twosAtCut {N J k : Nat} (guard : HighDomain N J)
    (run : Twos J k) :
    Segment J (orbit J k) k (2*k) (4^k-3^k) := by
  obtain ⟨above,_,phase,_⟩ := guard
  exact twos_segment_of_word (by omega) (by omega) run

/-- Four or more twos and a real one return to the lower mod-nine
    domain or descend, with smaller rank and a composed absolute book. -/
theorem afterFourTwosOne {N J Q j S B p : Nat} (large : 4831≤N) (guard : HighDomain N J)
    (origin : Segment N J j S B) (run : Twos J (p+4))
    (one : Segment (orbit J (p+4)) Q 1 1 1) :
    let r := p+4
    Segment N Q (j+r+1) (S+2*r+1)
      (3*(3^r*B+2^S*(4^r-3^r))+2^(S+2*r)) ∧
      (Descended N ∨ (Admitted N Q ∧ Q-N<J-N)) := by
  dsimp only
  have four : Twos J 4 := fun i hi => run i (by omega)
  have book : 256*orbit J 4=81*J+175 := twos_ledger_of_word four
  have lower := falling run (by omega : 4≤p+4)
  have last : 2*Q=3*orbit J (p+4)+1 := one.book
  have finalTwo := run (p+3) (by omega)
  rw [show p+3+1=p+4 by omega] at finalTwo
  have above := guard.1
  have width := guard.2.1
  have smaller : Q<J := by omega
  have price : Q<8*N := by omega
  have phase : Q%9=2 := by omega
  obtain ⟨qp,qo⟩ := endpointBits one (by decide)
  have history := compose (compose origin (twosAtCut guard run)) one
  simp only [Nat.pow_one,Nat.mul_one] at history
  refine ⟨history,?_⟩
  by_cases below : Q<N
  · exact Or.inl ⟨Q,_,_,_,qp,qo,below,history⟩
  · have stillAbove : N≤Q := Nat.le_of_not_gt below
    exact Or.inr ⟨⟨stillAbove,price,qo,phase⟩,Nat.sub_lt_sub_right stillAbove smaller⟩

/-- In the widened band a valuation at least four needs one prior two;
    a valuation three needs three prior twos. Both remain physical. -/
theorem afterStrongBreak {N J Q j S B k a : Nat} (large : 4831≤N)
    (guard : HighDomain N J) (origin : Segment N J j S B)
    (run : Twos J k) (tail : Segment (orbit J k) Q 1 a 1)
    (threshold : (1≤k ∧ 4≤a) ∨ (3≤k ∧ 3≤a)) :
    Segment N Q (j+k+1) (S+2*k+a)
      (3*(3^k*B+2^S*(4^k-3^k))+2^(S+2*k)) ∧ Q<J ∧ Q<3*N ∧ Outcome N J := by
  have book : 2^a*Q=3*orbit J k+1 := tail.book
  have above := guard.1
  have width := guard.2.1
  have ready : Q<J ∧ Q<3*N := by
    rcases threshold with ⟨hk,ha⟩ | ⟨hk,ha⟩
    · have first : 4*orbit J 1=3*J+1 := twos_ledger_of_word (K:=1) (fun i hi => run i (by omega))
      have lower := falling run hk
      have bound := Nat.mul_le_mul_right Q
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha)
      rw [book] at bound
      exact ⟨by omega,by omega⟩
    · have first : 64*orbit J 3=27*J+37 := twos_ledger_of_word (K:=3) (fun i hi => run i (by omega))
      have lower := falling run hk
      have bound := Nat.mul_le_mul_right Q
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) ha)
      rw [book] at bound
      exact ⟨by omega,by omega⟩
  have history := compose (compose origin (twosAtCut guard run)) tail
  simp only [Nat.pow_one,Nat.mul_one] at history
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  exact ⟨history,ready.1,ready.2,consumeUnderThree (Nat.le_trans (by decide) large)
    ready.1 ready.2 qp qo history⟩

/-- A real exit of valuation at least five already pays or descends,
    through the earlier source lemma, under the widened bound. -/
theorem afterFiveBreak {N J Q j S B k a : Nat} (large : 4831≤N)
    (guard : HighDomain N J) (origin : Segment N J j S B)
    (run : Twos J k) (tail : Segment (orbit J k) Q 1 a 1) (strong : 5≤a) :
    Paid N := by
  have history := compose origin (twosAtCut guard run)
  have lower := falling run (Nat.zero_le k)
  change orbit J k≤J at lower
  have upper := guard.2.1
  obtain ⟨qp,qo⟩ := endpointBits tail (by decide)
  by_cases live : 6≤orbit J k
  · exact fromStrongCut live (by omega) history tail strong qp qo
  · have book : 2^a*Q=3*orbit J k+1 := tail.book
    have power : 1≤2^a := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have bound := Nat.mul_le_mul_right Q power
    rw [book] at bound
    exact Or.inl ⟨Q,_,_,_,qp,qo,by omega,compose history tail⟩

/-- An actual (2,3) from the high phase has a shorter height allowance
    and explicit mod-nine residue while retaining the same original N. -/
theorem afterTwoThree {N J H j S B : Nat} (large : 4831≤N) (guard : HighDomain N J)
    (origin : Segment N J j S B) (tail : Segment J H 2 5 7) :
    Segment N H (j+2) (S+5) (9*B+2^S*7) ∧
      32*H=9*J+7 ∧ 4*H<17*N ∧ H%9=5 := by
  have book : 32*H=9*J+7 := tail.book
  have upper := guard.2.1
  exact ⟨compose origin tail,book,by omega,by omega⟩

end CollatzCharacterBridge.Front4bB112Overflow

#print axioms CollatzCharacterBridge.Front4bB112Overflow.overflowWord
#print axioms CollatzCharacterBridge.Front4bB112Overflow.afterOverflow
#print axioms CollatzCharacterBridge.Front4bB112Overflow.afterFourTwosOne
#print axioms CollatzCharacterBridge.Front4bB112Overflow.afterStrongBreak
#print axioms CollatzCharacterBridge.Front4bB112Overflow.afterFiveBreak
#print axioms CollatzCharacterBridge.Front4bB112Overflow.afterTwoThree
