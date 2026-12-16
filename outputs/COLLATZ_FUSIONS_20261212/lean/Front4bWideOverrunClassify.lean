import Front4bFirstOverrun
import Front4bWideOverrun

namespace CollatzCharacterBridge.Front4bWideOverrunClassify

open StagedCylinder (Segment compose)
open Front4bShortTwosFollowup (original firstCut firstCost firstCutHistory)
open Front4bFirstOverrun (Progress WeakPair sharpY fromV)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 450000

abbrev wideEntry (s : Nat) : Nat := 443+512*s

def W (s : Nat) : Nat := 1816336284827691666081878790484020881681178922081171+8*3^105*s

def wCost : Nat := 243*firstCost+2^154*287

private theorem wEquation (s : Nat) : 128*W s=243*firstCut (wideEntry s)+287 := by
  simp only [W,firstCut,wideEntry,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
  omega

private theorem wPhase (s : Nat) : W s%8=3 := by
  simp only [W,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.reduceMod]

private theorem wBounds {N Y X : Nat} (yLow : 15*N<2*Y) (yHigh : 4*Y<31*N)
    (book : 128*X=243*Y+287) : 14*N<X ∧ X<15*N := by
  have low : 14*N<X := by clear yHigh; omega
  have high : X<15*N := by clear yLow; omega
  exact ⟨low,high⟩

private theorem positiveFromLow {N X : Nat} (low : 14*N<X) : 0<X :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) low

private theorem oddFromPhase {X : Nat} (phase : X%8=3) : X%2=1 := by omega

private theorem modFourFromPhase {X : Nat} (phase : X%8=3) : X%4=3 := by omega

/-- Physical first overrun on the wider dyadic cylinder. -/
theorem wHistory (s : Nat) :
    let h := wideEntry s
    14*original h<W s ∧ W s<15*original h ∧ W s%8=3 ∧
      128*W s=243*firstCut h+287 ∧ Segment (original h) (W s) 104 161 wCost := by
  obtain ⟨yLow,yHigh⟩ := sharpY (wideEntry s)
  have book := wEquation s
  have phase := wPhase s
  have yp : 0<firstCut (wideEntry s) := by omega
  obtain ⟨_,_,_,_,yo,origin⟩ := firstCutHistory (wideEntry s)
  obtain ⟨low,high⟩ := wBounds yLow yHigh book
  have tail : Segment (firstCut (wideEntry s)) (W s) 5 7 287 :=
    compile_word [1,2,1,1,2] yp yo (positiveFromLow low) (oddFromPhase phase)
      (by simp [ValWord]) book
  exact ⟨low,high,phase,book,compose origin tail⟩

/-- The two unresolved cases keep their original and local books. -/
def WideResidual (N X : Nat) : Prop :=
  (∃ U, Segment X U 2 3 5 ∧ Segment N U 106 164 (9*wCost+2^161*5)) ∨
  (∃ U, Segment X U 2 4 5 ∧ Segment N U 106 165 (9*wCost+2^161*5) ∧ WeakPair U)

private theorem phaseAfterOne {X P : Nat} (phase : X%8=3)
    (book : 3*X+1=2*P) : P%4=1 := by omega

private theorem secondAtLeastTwo {P U b : Nat} (phase : P%4=1) (odd : U%2=1)
    (live : 1≤b) (book : 3*P+1=2^b*U) : 2≤b := by
  by_cases hb : 2≤b
  · exact hb
  · have one : b=1 := by clear book; omega
    subst b
    change 3*P+1=2*U at book
    omega

private theorem afterThreeBook {Y X U : Nat} (first : 128*X=243*Y+287)
    (last : 16*U=9*X+5) : 2048*U=2187*Y+3223 := by omega

private theorem afterThreeBounds {N Y U : Nat} (_large : 32≤N)
    (yLow : 15*N<2*Y) (yHigh : 4*Y<31*N)
    (book : 2048*U=2187*Y+3223) : 8*N<U ∧ U<9*N ∧ U%9=2 := by
  have low : 8*N<U := by clear _large yHigh; omega
  have high : U<9*N := by clear yLow; omega
  have phase : U%9=2 := by clear _large yLow yHigh low high; omega
  exact ⟨low,high,phase⟩

private theorem remainingThree {b : Nat} (low : 2≤b) (high : ¬4≤b) (notTwo : b≠2) : b=3 := by omega

private theorem aboveSeven {N Y : Nat} (low : 15*N<2*Y) : 7*N<Y := by omega

/-- Classify the forced one from the wide overrun and the valuation that
follows it. The strong case consumes its physical continuation. -/
theorem allW (s : Nat) :
    Progress (original (wideEntry s)) (firstCut (wideEntry s)) ∨
      WideResidual (original (wideEntry s)) (W s) := by
  obtain ⟨large,_,yWindow,_,_,_⟩ := firstCutHistory (wideEntry s)
  obtain ⟨yLow,yHigh⟩ := sharpY (wideEntry s)
  obtain ⟨low,high,phase,book,origin⟩ := wHistory s
  let X := W s
  let P := step X
  let U := step P
  have xPhase : X%4=3 := modFourFromPhase phase
  have pBook : 3*X+1=2*P := by
    simpa only [P,Nat.mul_comm (step X) 2] using (step_mul_two xPhase).symm
  have first : Segment X P 1 1 1 :=
    P5R3S5.step_segment X 1 (positiveFromLow low) (oddFromPhase phase) (by decide) pBook
  have pOdd : P%2=1 := step_odd X
  obtain ⟨b,blive,bf⟩ := P5R3S5.actual_step_factor P pOdd
  have atLeast : 2≤b := secondAtLeastTwo (phaseAfterOne phase pBook) (step_odd P) blive bf
  have last : Segment P U 1 b 1 := P5R3S5.step_segment P b (step_pos X) pOdd blive bf
  have tail : Segment X U 2 (1+b) 5 := compose first last
  by_cases strong : 4≤b
  · exact Or.inl (Front4bWideOverrun.wideStrongExit large yLow yWindow high origin tail strong)
  by_cases two : b=2
  · subst b
    exact Or.inr (Or.inl ⟨U,tail,compose origin tail⟩)
  have three : b=3 := remainingThree atLeast strong two
  subst b
  have vBook := afterThreeBook book (show 16*U=9*X+5 from tail.book)
  obtain ⟨uLower,uUpper,uPhase⟩ := afterThreeBounds large yLow yHigh vBook
  exact (fromV large (aboveSeven yLow) yWindow uLower uUpper uPhase (step_odd P) vBook
    (compose origin tail)).elim Or.inl
      (fun weak => Or.inr (Or.inr ⟨U,tail,compose origin tail,weak⟩))

end CollatzCharacterBridge.Front4bWideOverrunClassify
