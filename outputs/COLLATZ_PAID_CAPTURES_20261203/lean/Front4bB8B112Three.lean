import Front4bB8Integration

namespace CollatzCharacterBridge.Front4bB8B112Three

open A2CertifiedLanding (Descended)
open Front4bB8Debt (Admitted)
open Front4bB8Weak (Outcome consumeUnderThree)
open StagedCylinder (Segment compose)
open TwosCompression (Twos)

set_option maxHeartbeats 500000

/-- The weak prefix B,(1,1,2) followed by the real valuation three. -/
theorem threeWord {Y L P : Nat} (head : Segment Y L 5 7 341)
    (three : Segment L P 1 3 1) : Segment Y P 6 10 1151 :=
  compose head three

/-- The cut after valuation three keeps its full original history,
    with enough contraction saved to price subsequent physical exits. -/
theorem afterThreeCut {N Y P j S B : Nat} (guard : Admitted N Y)
    (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151) :
    Segment N P (j+6) (S+10) (729*B+2^S*1151) ∧ 4*P≤3*Y ∧ P<6*N ∧ P%9=5 := by
  obtain ⟨above,width,_,_⟩ := guard
  have ledger : 1024*P=729*Y+1151 := word.book
  exact ⟨compose origin word,by omega,by omega,by omega⟩

private theorem positiveOdd {Z Q r s C : Nat} (word : Segment Z Q r s C) (live : 0<r) :
    0<Q ∧ Q%2=1 := by
  rw [←A2Header.physical_endpoint word.physical,show r=(r-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

private theorem strongWidth {P Q a : Nat} (exponent : 3≤a)
    (book : 2^a*Q=3*P+1) : 8*Q≤3*P+1 := by
  rw [←book]
  exact Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) exponent)

/-- The next valuation at least three after the alpha-three cut enters
    the combined consumer strictly below the old admitted cut Y. -/
theorem afterThreeStrong {N Y P Q j S B a : Nat} (large : 4831≤N) (guard : Admitted N Y)
    (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151)
    (tail : Segment P Q 1 a 1) (strong : 3≤a) :
    Segment N Q (j+7) (S+(10+a)) (2187*B+2^S*4477) ∧ Q<Y ∧ Q<3*N ∧ Outcome N Y := by
  obtain ⟨_,margin,width,_⟩ := afterThreeCut guard origin word
  have bound : 8*Q≤3*P+1 := strongWidth strong tail.book
  have above := guard.1
  have less : Q<Y := by omega
  have price : Q<3*N := by omega
  have localWord : Segment Y Q 7 (10+a) 4477 := compose word tail
  have history := compose origin localWord
  obtain ⟨qp,qo⟩ := positiveOdd tail (by decide)
  exact ⟨history,less,price,consumeUnderThree (Nat.le_trans (by decide) large)
    less price qp qo history⟩

private theorem laterTwos {P p : Nat} (run : Twos P (p+1)) :
    orbit P (p+1)≤orbit P 1 ∧ orbit P (p+1)%3=1 := by
  induction p with
  | zero =>
    have first := run 0 (by decide)
    change 3*P+1=4*orbit P 1 at first
    change orbit P 1≤orbit P 1 ∧ orbit P 1%3=1
    exact ⟨Nat.le_refl _,by omega⟩
  | succ p ih =>
    have prior := ih (fun i hi => run i (by omega))
    have next := run (p+1) (by omega)
    have positive : 0<orbit P (p+1) := step_pos _
    exact ⟨by omega,by omega⟩

private theorem admitLower {N Y Q j S B : Nat} (width : Y<8*N) (less : Q<Y)
    (positive : 0<Q) (odd : Q%2=1) (phase : Q%9=2) (origin : Segment N Q j S B) :
    Descended N ∨ (Admitted N Q ∧ Q-N<Y-N) := by
  by_cases small : Q<N
  · exact Or.inl ⟨Q,j,S,B,positive,odd,small,origin⟩
  · have above : N≤Q := Nat.le_of_not_gt small
    exact Or.inr ⟨⟨above,by omega,odd,phase⟩,Nat.sub_lt_sub_right above less⟩

private theorem twosHistory {N Y P Q p j S B a : Nat}
    (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151) (run : Twos P (p+1))
    (tail : Segment (orbit P (p+1)) Q 1 a 1) :
    let r := p+1
    Segment N Q (j+6+r+1) (S+10+2*r+a)
      (3*(3^r*(729*B+2^S*1151)+2^(S+10)*(4^r-3^r))+2^(S+10+2*r)) := by
  dsimp only
  obtain ⟨pp,po⟩ := positiveOdd word (by decide)
  have steps := A2LongDosePhysicalWordBridge.twos_segment_of_word pp po run
  simpa only [Nat.pow_one,Nat.mul_one] using compose (compose (compose origin word) steps) tail

/-- Any positive run of twos followed by a physical one either descends or
    readmits at a smaller rank with exactly the same domain and seed N. -/
theorem afterThreeTwosOne {N Y P Q p j S B : Nat}
    (guard : Admitted N Y) (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151)
    (run : Twos P (p+1)) (tail : Segment (orbit P (p+1)) Q 1 1 1) :
    let r := p+1
    Segment N Q (j+6+r+1) (S+10+2*r+1)
      (3*(3^r*(729*B+2^S*1151)+2^(S+10)*(4^r-3^r))+2^(S+10+2*r)) ∧
      (Descended N ∨ (Admitted N Q ∧ Q-N<Y-N)) := by
  dsimp only
  obtain ⟨_,margin,_,_⟩ := afterThreeCut guard origin word
  obtain ⟨lower,phase⟩ := laterTwos run
  have first : 3*P+1=4*orbit P 1 := run 0 (by omega)
  have last : 2*Q=3*orbit P (p+1)+1 := tail.book
  have height := guard.2.1
  have above := guard.1
  have less : Q<Y := by omega
  have phaseQ : Q%9=2 := by omega
  have history := twosHistory origin word run tail
  obtain ⟨qp,qo⟩ := positiveOdd tail (by decide)
  exact ⟨history,admitLower height less qp qo phaseQ history⟩

/-- A positive run of twos and a strong exit also enter the three-N
    consumer while preserving the entire physical history. -/
theorem afterThreeTwosStrong {N Y P Q p j S B a : Nat} (large : 4831≤N)
    (guard : Admitted N Y) (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151)
    (run : Twos P (p+1)) (tail : Segment (orbit P (p+1)) Q 1 a 1) (strong : 3≤a) :
    let r := p+1
    Segment N Q (j+6+r+1) (S+10+2*r+a)
      (3*(3^r*(729*B+2^S*1151)+2^(S+10)*(4^r-3^r))+2^(S+10+2*r)) ∧
      Q<Y ∧ Q<3*N ∧ Outcome N Y := by
  dsimp only
  obtain ⟨_,margin,width,_⟩ := afterThreeCut guard origin word
  have lower := (laterTwos run).1
  have first : 3*P+1=4*orbit P 1 := run 0 (by omega)
  have bound : 8*Q≤3*orbit P (p+1)+1 := strongWidth strong tail.book
  have above := guard.1
  have less : Q<Y := by omega
  have price : Q<3*N := by omega
  have history := twosHistory origin word run tail
  obtain ⟨qp,qo⟩ := positiveOdd tail (by decide)
  exact ⟨history,less,price,consumeUnderThree (Nat.le_trans (by decide) large)
    less price qp qo history⟩

/-- The word (1,3) after alpha three yields a strictly smaller admitted
    cut, or a physical descent, with the composed original book. -/
theorem afterThreeOneThree {N Y P Q j S B : Nat}
    (guard : Admitted N Y) (origin : Segment N Y j S B) (word : Segment Y P 6 10 1151)
    (tail : Segment P Q 2 4 5) :
    Segment N Q (j+8) (S+14) (6561*B+2^S*15479) ∧
      (Descended N ∨ (Admitted N Q ∧ Q-N<Y-N)) := by
  obtain ⟨_,margin,_,_⟩ := afterThreeCut guard origin word
  have ledger : 16*Q=9*P+5 := tail.book
  have above := guard.1
  have less : Q<Y := by omega
  have phase : Q%9=2 := by omega
  have localWord : Segment Y Q 8 14 15479 := compose word tail
  have history := compose origin localWord
  obtain ⟨qp,qo⟩ := positiveOdd tail (by decide)
  exact ⟨history,admitLower guard.2.1 less qp qo phase history⟩

end CollatzCharacterBridge.Front4bB8B112Three

#print axioms CollatzCharacterBridge.Front4bB8B112Three.threeWord
#print axioms CollatzCharacterBridge.Front4bB8B112Three.afterThreeCut
#print axioms CollatzCharacterBridge.Front4bB8B112Three.afterThreeStrong
#print axioms CollatzCharacterBridge.Front4bB8B112Three.afterThreeTwosOne
#print axioms CollatzCharacterBridge.Front4bB8B112Three.afterThreeTwosStrong
#print axioms CollatzCharacterBridge.Front4bB8B112Three.afterThreeOneThree
