import Front4bB8Weak
import Front4bB8Debt

namespace CollatzCharacterBridge.Front4bB8Integration

open Front4bB8Debt (Admitted afterTwosOne afterTwosStrong)
open Front4bB8Weak (Outcome consumeUnderThree)
open StagedCylinder (Segment compose)
open TwosCompression (Twos count compress)

set_option maxHeartbeats 500000

/-- Classify the maximal physical run starting with a two.
The lone-dose B branch exposes its local book and the composed original history. -/
theorem classifyTwo {N Y j S B : Nat} (large : 4831≤N) (guard : Admitted N Y)
    (origin : Segment N Y j S B) (first : 3*Y+1=4*step Y) :
    Outcome N Y ∨
      (∃ Q j' S' B', Admitted N Q ∧ Q-N<Y-N ∧ Segment N Q j' S' B') ∨
      (∃ Q, Segment Y Q 2 3 7 ∧ Segment N Q (j+2) (S+3) (9*B+2^S*7)) := by
  have live : 1<Y := by have lo := guard.1; omega
  have yp : 0<Y := by omega
  have yo : Y%2=1 := guard.2.2.1
  obtain ⟨k,reserve⟩ := oddPart_factor (Y-1) (by omega)
  let H := oddPart (Y-1)
  change Y-1=2^k*H at reserve
  have ⟨hp,ho⟩ := oddPart_pos_and_odd (Y-1) (by omega)
  change 0<H at hp
  change H%2=1 at ho
  have positive : 1≤k := by
    cases k with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at reserve; omega
    | succ k => omega
  have shape : Y=TwosCompression.seed k H := by unfold TwosCompression.seed; omega
  have cert := compress k H positive hp ho
  let r := count k
  let U := orbit Y r
  have terminal : U=TwosCompression.endpoint k H := by
    change orbit Y r=TwosCompression.endpoint k H
    rw [shape]
    exact cert.endpoint_eq
  have run : Twos Y r := by rw [shape]; exact cert.physical_twos
  have stop : ¬Twos Y (r+1) := by rw [shape]; exact cert.maximal
  have nonempty : 1≤r := by
    by_cases empty : r=0
    · have begins : Twos Y 1 := by
        intro i hi
        have zero : i=0 := by omega
        subst i
        exact first
      rw [empty] at stop
      exact (stop begins).elim
    · omega
  have up : 0<U := orbit_pos Y yp r
  have uo : U%2=1 := orbit_odd Y yo r
  by_cases even : k%2=0
  · obtain ⟨a,strong,factor⟩ := (cert.even_branch even).2
    rw [←terminal] at factor
    have tail := P5R3S5.step_segment U a up uo (by omega) factor
    have countEq : r=(r-1)+1 := by omega
    have run' : Twos Y ((r-1)+1) := by rw [←countEq]; exact run
    have tail' : Segment (orbit Y ((r-1)+1)) (step U) 1 a 1 := by rw [←countEq]; exact tail
    obtain ⟨less,width,history⟩ := afterTwosStrong guard origin run' tail' strong
    exact Or.inl (consumeUnderThree (Nat.le_trans (by decide) large) less width
      (step_pos _) (step_odd _) history)
  · have factor := cert.odd_branch (by omega : k%2=1)
    rw [←terminal] at factor
    have one := P5R3S5.step_segment U 1 up uo (by decide) factor
    by_cases lone : r=1
    · have cut : U=step Y := by change orbit Y r=step Y; rw [lone]; rfl
      have tail : Segment (step Y) (step U) 1 1 1 := by rw [←cut]; exact one
      have two := P5R3S5.step_segment Y 2 yp yo (by decide) first
      have word : Segment Y (step U) 2 3 7 := compose two tail
      exact Or.inr (Or.inr ⟨step U,word,compose origin word⟩)
    · have countEq : r=(r-2)+2 := by omega
      have run' : Twos Y ((r-2)+2) := by rw [←countEq]; exact run
      have one' : Segment (orbit Y ((r-2)+2)) (step U) 1 1 1 := by rw [←countEq]; exact one
      rcases afterTwosOne large guard origin run' one' (step_pos _) (step_odd _) with
        descent | ⟨admitted,lower,history⟩
      · exact Or.inl (Or.inl (Or.inl descent))
      · exact Or.inr (Or.inl ⟨step U,_,_,_,admitted,lower,history⟩)

/-- A physical four after B,(1,1,2) contracts back into the combined
    consumer, with both the local and the original clock accounted for. -/
theorem afterBOneOneTwoFour {N Y L Q j S B : Nat} (large : 4831≤N)
    (guard : Admitted N Y) (origin : Segment N Y j S B)
    (head : Segment Y L 5 7 341) (four : Segment L Q 1 4 1) :
    Segment N Q (j+6) (S+11) (729*B+2^S*1151) ∧ Q<Y ∧ Q<3*N ∧ Outcome N Y := by
  have word : Segment Y Q 6 11 1151 := compose head four
  have ledger : 2048*Q=729*Y+1151 := word.book
  have above := guard.1
  have window := guard.2.1
  have below : Q<Y := by omega
  have width : Q<3*N := by omega
  have qp : 0<Q := by rw [←A2Header.physical_endpoint four.physical]; exact step_pos L
  have qo : Q%2=1 := by rw [←A2Header.physical_endpoint four.physical]; exact step_odd L
  have history := compose origin word
  exact ⟨history,below,width,consumeUnderThree (Nat.le_trans (by decide) large)
    below width qp qo history⟩

end CollatzCharacterBridge.Front4bB8Integration

#print axioms CollatzCharacterBridge.Front4bB8Integration.classifyTwo
#print axioms CollatzCharacterBridge.Front4bB8Integration.afterBOneOneTwoFour
