import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bWideOverrun

open Front4bB8Debt (Admitted)
open Front4bB8Weak (Outcome consumeUnderThree)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 450000

/-- A certified outcome or a physical entry into B8 strictly below `Y`. -/
def Progress (N Y : Nat) : Prop :=
  Outcome N Y ∨ ∃ Q j S B, Q < Y ∧ Segment N Q j S B ∧ Admitted N Q

private theorem stepBound {X Q a d : Nat} (edge : Segment X Q 1 a 1) (le : d ≤ a) :
    2^d*Q ≤ 3*X+1 := by
  rw [←edge.book]
  exact Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : (0:Nat)<2) le)

private theorem widthForOne {N Y X : Nat} (high : X < 5*N) (yLow : 15*N < 2*Y) :
    3*X+1 < 2*Y := by omega

private theorem quarterPhase {X P : Nat} (book : 4*P=3*X+1) : P%3=1 := by omega

private theorem widthAfterTwoStrong {N X P U : Nat} (high : X<5*N)
    (first : 4*P=3*X+1) (last : 4*U≤3*P+1) : U<3*N := by omega

private theorem progressUnderThree {N Y Q j S B : Nat} (large : 32 ≤ N)
    (yLow : 15*N < 2*Y) (width : Q < 3*N) (positive : 0 < Q) (odd : Q%2=1)
    (history : Segment N Q j S B) : Progress N Y := by
  have below : Q < Y := by clear large positive odd history; omega
  exact Or.inl (consumeUnderThree large below width positive odd history)

private theorem returnFromPhaseOne {N Y X Q j S B : Nat} (highY : Y < 8*N)
    (below : 3*X+1 < 2*Y) (phase : X%3=1)
    (origin : Segment N X j S B) (edge : Segment X Q 1 1 1) : Progress N Y := by
  have book : 2*Q=3*X+1 := edge.book
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint edge.physical]
    exact ⟨step_pos _,step_odd _⟩
  have history := compose origin edge
  by_cases low : Q < N
  · exact Or.inl (Or.inl (Or.inl ⟨Q,_,_,_,bits.1,bits.2,low,history⟩))
  have smaller : Q < Y := by clear highY phase origin edge bits history low; omega
  have qPhase : Q%9=2 := by clear highY below origin edge bits history low smaller; omega
  have qCap : Q < 8*N := Nat.lt_trans smaller highY
  exact Or.inr ⟨Q,_,_,_,smaller,history,⟨Nat.le_of_not_gt low,qCap,bits.2,qPhase⟩⟩

/-- A phase-one cut below `5N` enters B8 or the consumer under `3N`
within at most two physical returns. -/
theorem consumePhaseOne {N Y X j S B : Nat} (large : 32≤N) (yLow : 15*N<2*Y)
    (yHigh : Y<8*N) (high : X<5*N) (xp : 0<X) (odd : X%2=1) (phase : X%3=1)
    (origin : Segment N X j S B) : Progress N Y := by
  obtain ⟨a,alive,af⟩ := P5R3S5.actual_step_factor X odd
  have first := P5R3S5.step_segment X a xp odd alive af
  by_cases one : a=1
  · subst a
    exact returnFromPhaseOne yHigh (widthForOne high yLow) phase origin first
  by_cases strong : 3≤a
  · have upper : 8*step X≤3*X+1 := stepBound first strong
    have width : step X < 3*N := by
      clear large yLow yHigh xp odd phase origin af first one strong alive
      omega
    exact progressUnderThree large yLow width (step_pos _) (step_odd _) (compose origin first)
  have two : a=2 := by clear large yLow yHigh high xp odd phase origin af first; omega
  subst a
  let P := step X
  have pb : 4*P=3*X+1 := first.book
  have pp : 0<P := step_pos _
  have po : P%2=1 := step_odd _
  have atP := compose origin first
  obtain ⟨b,blive,bf⟩ := P5R3S5.actual_step_factor P po
  have last := P5R3S5.step_segment P b pp po blive bf
  by_cases one : b=1
  · subst b
    have pp3 : P%3=1 := quarterPhase pb
    have pHigh : P<5*N := by
      clear large yLow yHigh xp odd phase origin alive af first pp po atP blive bf last pp3
      omega
    exact returnFromPhaseOne yHigh (widthForOne pHigh yLow) pp3 atP last
  have twoOrMore : 2≤b := by
    clear large yLow yHigh high xp odd phase origin alive af first pb pp po atP bf last
    omega
  have upper : 4*step P≤3*P+1 := stepBound last twoOrMore
  have width : step P < 3*N := widthAfterTwoStrong high pb upper
  exact progressUnderThree large yLow width (step_pos _) (step_odd _) (compose atP last)

/-- The wide overrun connector with `b ≥ 4` supplies a same-seed outcome
or a strict B8 entry. The history is composed from the original seed. -/
theorem wideStrongExit {N Y W U j S B b : Nat} (large : 32≤N) (yLow : 15*N<2*Y)
    (yHigh : Y<8*N) (high : W<15*N) (history : Segment N W j S B)
    (edge : Segment W U 2 (1+b) 5) (strong : 4≤b) : Progress N Y := by
  have book : 2^(1+b)*U=9*W+5 := edge.book
  have bits : 0<U ∧ U%2=1 := by
    rw [←A2Header.physical_endpoint edge.physical]
    exact ⟨step_pos _,step_odd _⟩
  have whole := compose history edge
  by_cases four : b=4
  · subst b
    change 32*U=9*W+5 at book
    have uHigh : U<5*N := by clear large yLow yHigh history edge bits whole strong; omega
    have phase : U%3=1 := by clear large yLow yHigh history edge bits whole strong high uHigh; omega
    exact consumePhaseOne large yLow yHigh uHigh bits.1 bits.2 phase whole
  have exponent : 6≤1+b := by clear large yLow yHigh high history edge book bits whole; omega
  have power : 64≤2^(1+b) := Nat.pow_le_pow_right (by decide : (0:Nat)<2) exponent
  have bound := Nat.mul_le_mul_right U power
  rw [book] at bound
  have width : U<3*N := by clear large yLow yHigh history edge book bits whole strong four exponent power; omega
  exact progressUnderThree large yLow width bits.1 bits.2 whole

end CollatzCharacterBridge.Front4bWideOverrun
