import Front4bAM2A4BAOneCapture
import Front4bOneTwoRenewal

namespace CollatzCharacterBridge.Front4bB8Weak

open A2BoundedReducer (RemainingBelow remaining_strict)
open A2CertifiedLanding (reduce_window_certified)
open A2FirstCrossingFusion (Paid)
open Front4bOneTwoRenewal (PairedFrontier renewIncludingIsolated)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 350000
set_option maxRecDepth 16000

def FrontierBelow (N X : Nat) : Prop :=
  ∃ V j S B, N≤V ∧ V<X ∧ V<3*N ∧ V%4=3 ∧ PairedFrontier V ∧ Segment N V j S B

def Outcome (N X : Nat) : Prop := Paid N ∨ RemainingBelow N X ∨ FrontierBelow N X

private theorem reduceA2 {N X Q j S B : Nat} (seed : 32≤N) (below : Q<X)
    (width : Q<2*N+1) (positive : 0<Q) (odd : Q%2=1) (history : Segment N Q j S B) :
    Outcome N X := by
  rcases reduce_window_certified (by omega : 1<N) history positive odd width with
    descent | paid | remaining
  · exact Or.inl (Or.inl descent)
  · exact Or.inl (Or.inr paid)
  · exact Or.inr (Or.inl (remaining_strict remaining below))

private theorem reduceRenewals {N X Q j S B : Nat} (seed : 32≤N) (below : Q<X)
    (width : Q<3*N) (phase : Q%4=3) (history : Segment N Q j S B) :
    Outcome N X := by
  rcases renewIncludingIsolated seed width phase history with
    paid | ⟨V,m,d,C,above,bound,phaseV,frontier,_,origin⟩
  · exact Or.inl paid
  · exact Or.inr (Or.inr ⟨V,_,_,_,above,by omega,by omega,phaseV,frontier,origin⟩)

private theorem atLeastTwo {Q a : Nat} (positive : 1≤a) (phase : Q%4≠3)
    (real : 3*Q+1=2^a*step Q) : 2≤a := by
  by_cases one : a=1
  · subst a
    change 3*Q+1=2*step Q at real
    have odd := step_odd Q
    omega
  · omega

private theorem stepBound {Q R a k : Nat} (bound : k≤a)
    (real : 3*Q+1=2^a*R) : 2^k*R≤3*Q+1 := by
  rw [real]
  exact Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : (0:Nat)<2) bound)

/-- Below three times N, a physical cut strictly below X gives a paid
    terminal, an A2 remainder, or the exact paired-renewal frontier. -/
theorem consumeUnderThree {N X Q j S B : Nat} (seed : 32≤N) (below : Q<X)
    (width : Q<3*N) (positive : 0<Q) (odd : Q%2=1) (history : Segment N Q j S B) :
    Outcome N X := by
  by_cases small : Q<N
  · exact Or.inl (Or.inl ⟨Q,j,S,B,positive,odd,small,history⟩)
  by_cases phase : Q%4=3
  · exact reduceRenewals seed below width phase history
  obtain ⟨a,live,real⟩ := P5R3S5.actual_step_factor Q odd
  have twoOrMore := atLeastTwo live phase real
  have next := P5R3S5.step_segment Q a positive odd live real
  let R := step Q
  change 3*Q+1=2^a*R at real
  have hp : 0<R := step_pos _
  have ho : R%2=1 := step_odd _
  by_cases strong : 3≤a
  · have upper : 8*R≤3*Q+1 := stepBound strong real
    exact reduceA2 seed (by omega) (by omega) hp ho (compose history next)
  · have twice : a=2 := by omega
    rw [twice] at real
    change 3*Q+1=4*R at real
    have lower : R<X := by omega
    have widthR : R<3*N := by omega
    have initial :=  compose history next
    by_cases phaseR : R%4=3
    · exact reduceRenewals seed lower widthR phaseR initial
    obtain ⟨b,liveR,realR⟩ := P5R3S5.actual_step_factor R ho
    have twoR := atLeastTwo liveR phaseR realR
    have last := P5R3S5.step_segment R b hp ho liveR realR
    let T := step R
    change 3*R+1=2^b*T at realR
    have upper : 4*T≤3*R+1 := stepBound twoR realR
    exact reduceA2 seed (by omega) (by omega) (step_pos R) (step_odd R)
      (compose initial last)

/-- Appending the physical valuation three to the b=8 weak prefix gives
    a strict cut within the range of the combined consumer. -/
theorem afterWeakThree {N X Y Q j S B : Nat} (large : 4831≤N) (guard : N≤X)
    (yHeight : Y<8*N) (origin : Segment N X j S B)
    (weak : Segment X Y 28 43 148958404942837) (third : Segment Y Q 1 3 1) :
    Segment N Q (j+29) (S+46) (3^29*B+2^S*455671307850719) ∧
      Q<X ∧ Q<3*N ∧ Outcome N X := by
  have word : Segment X Q 29 46 455671307850719 := by
    simpa only [Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] using compose weak third
  have ledger : 70368744177664*Q=68630377364883*X+455671307850719 := by
    simpa only [Nat.reducePow] using word.book
  have endBook : 8*Q=3*Y+1 := third.book
  have floor : 4831≤X := Nat.le_trans large guard
  have diff : 455671307850719<1738366812781*X :=
    Nat.lt_of_lt_of_le (by decide : 455671307850719<1738366812781*4831)
      (Nat.mul_le_mul_left _ floor)
  have less : Q<X := by
    apply Nat.lt_of_mul_lt_mul_left (a:=70368744177664)
    rw [ledger]
    calc
      _ < 68630377364883*X+1738366812781*X := Nat.add_lt_add_left diff _
      _ = _ := by rw [←Nat.add_mul]
  have width : Q<3*N := by
    clear diff ledger word origin weak third large guard floor less
    omega
  have qp : 0<Q := by rw [←A2Header.physical_endpoint third.physical]; exact step_pos Y
  have qo : Q%2=1 := by rw [←A2Header.physical_endpoint third.physical]; exact step_odd Y
  have history := compose origin word
  exact ⟨history,less,width,consumeUnderThree (Nat.le_trans (by decide) large) less width qp qo history⟩

/-- After the weak cut, the real word (1,4) also gives a strict entrance
    into the combined consumer, now ranked against Y itself. -/
theorem afterWeakOneFour {N Y Q j S B : Nat} (large : 4831≤N)
    (yHeight : Y<8*N) (origin : Segment N Y j S B) (word : Segment Y Q 2 5 5) :
    Segment N Q (j+2) (S+5) (9*B+2^S*5) ∧ Q<Y ∧ Q<3*N ∧ Outcome N Y := by
  have ledger : 32*Q=9*Y+5 := word.book
  have less : Q<Y := by omega
  have width : Q<3*N := by omega
  have qp : 0<Q := by rw [←A2Header.physical_endpoint word.physical]; exact step_pos (step Y)
  have qo : Q%2=1 := by rw [←A2Header.physical_endpoint word.physical]; exact step_odd (step Y)
  have history := compose origin word
  exact ⟨history,less,width,consumeUnderThree (Nat.le_trans (by decide) large)
    less width qp qo history⟩

end CollatzCharacterBridge.Front4bB8Weak

#print axioms CollatzCharacterBridge.Front4bB8Weak.consumeUnderThree
#print axioms CollatzCharacterBridge.Front4bB8Weak.afterWeakThree
#print axioms CollatzCharacterBridge.Front4bB8Weak.afterWeakOneFour
