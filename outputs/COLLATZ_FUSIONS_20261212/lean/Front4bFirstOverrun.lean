import Front4bShortConnectorsFusion

namespace CollatzCharacterBridge.Front4bFirstOverrun

open StagedCylinder (Segment compose)
open Front4bShortTwosFollowup (original firstCut firstCost firstCutHistory)
open Front4bShortConnectorsFusion (afterStrong afterOneThree afterNarrowPaidPair outcomeMono)
open Front4bB8Weak (Outcome)
open Front4bB8Debt (Admitted)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open TwosCompression (Twos)

set_option maxHeartbeats 750000
set_option maxRecDepth 16000

abbrev entry (g : Nat) : Nat := 443+2048*g

def V (g : Nat) : Nat := 1021689160215576562171056819647261745945663143670659+2*3^107*g

def vCost : Nat := 2187*firstCost+3223*2^154

/-- The arithmetic bounds at Y follow from its actual affine cylinder. -/
theorem sharpY (h : Nat) : 15*original h<2*firstCut h ∧ 4*firstCut h<31*original h := by
  change 15*(66454686090409977798212283931043256094246770418503+2^147*3*(49+256*h))
      <2*firstCut h ∧ 4*firstCut h<
      31*(66454686090409977798212283931043256094246770418503+2^147*3*(49+256*h))
  simp only [firstCut,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
  omega

private theorem vBounds {N Y X : Nat} (_large : 32≤N) (yLow : 15*N<2*Y)
    (yHigh : 4*Y<31*N) (book : 2048*X=2187*Y+3223) :
    8*N<X ∧ X<9*N ∧ X%9=2 := by
  have low : 8*N<X := by clear yHigh; omega
  have high : X<9*N := by clear yLow; omega
  have phase : X%9=2 := by clear yLow yHigh low high _large; omega
  exact ⟨low,high,phase⟩

/-- The first exit with valuation three preserves the original 106-return book. -/
theorem vHistory (g : Nat) :
    let h := entry g
    8*original h<V g ∧ V g<9*original h ∧ V g%9=2 ∧ V g%2=1 ∧
      2048*V g=2187*firstCut h+3223 ∧ Segment (original h) (V g) 106 165 vCost := by
  obtain ⟨large,_,_,_,yo,history⟩ := firstCutHistory (entry g)
  obtain ⟨low,high⟩ := sharpY (entry g)
  have yp : 0<firstCut (entry g) := by omega
  have book : 2048*V g=2187*firstCut (entry g)+3223 := by
    simp only [V,firstCut,entry,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
    omega
  have vo : V g%2=1 := by
    simp only [V,Nat.reducePow,Nat.reduceMul]
    omega
  obtain ⟨xl,xh,phase⟩ := vBounds large low high book
  have xp : 0<V g := Nat.lt_of_le_of_lt (Nat.zero_le _) xl
  have suffix : Segment (firstCut (entry g)) (V g) 7 11 3223 :=
    compile_word [1,2,1,1,2,1,3] yp yo xp vo (by simp [ValWord]) book
  exact ⟨xl,xh,phase,vo,book,
    by simpa only [vCost,Nat.mul_comm 3223] using compose history suffix⟩

/-- A physical auxiliary predecessor supplies the price bound for the old
    dose consumer. The original book still starts at N and reaches V. -/
theorem pricedPredecessor {Y X : Nat} (yLarge : 32≤Y) (phase : X%9=2) (odd : X%2=1)
    (book : 2048*X=2187*Y+3223) :
    ∃ P, 0<P ∧ P<Y ∧ Segment P X 2 3 7 := by
  let P := 8*(X/9)+1
  have h : X=9*(X/9)+2 := by
    have split := Nat.mod_add_div X 9
    rw [phase] at split
    omega
  have edge : 8*X=9*P+7 := by dsimp only [P]; clear book; omega
  have po : P%2=1 := by dsimp only [P]; omega
  have smaller : P<Y := by clear h phase odd po; omega
  have pp : 0<P := by dsimp only [P]; omega
  have xp : 0<X := by clear book; omega
  exact ⟨P,pp,smaller,compile_word [2,1] pp po xp odd (by simp [ValWord]) edge⟩

def Progress (N Y : Nat) : Prop :=
  Outcome N Y ∨ ∃ Q j S B, Q<Y ∧ Segment N Q j S B ∧ Admitted N Q

/-- These are the only pairs left by the two-step classifier. -/
def WeakPair (X : Nat) : Prop :=
  ∃ a b : Nat, (a=1 ∧ (b=1 ∨ b=2) ∨ a=2 ∧ b=1) ∧
    Segment X (step X) 1 a 1 ∧ Segment (step X) (step (step X)) 1 b 1

private theorem transportProgress {N P Y : Nat} (strict : P<Y) (h : Progress N P) :
    Progress N Y := by
  rcases h with out | ⟨Q,j,S,B,below,history,b8⟩
  · exact Or.inl (outcomeMono strict out)
  · exact Or.inr ⟨Q,j,S,B,by omega,history,b8⟩

/-- Two actual doses settle every continuation of that prefix. No final
    valuation is assumed and the legacy consumer gets its exact price. -/
theorem fromTwoTwos {N Y X j S B : Nat} (large : 32≤N) (yHigh : Y<8*N)
    (_yLow : 7*N<Y) (phase : X%9=2) (odd : X%2=1)
    (book : 2048*X=2187*Y+3223) (origin : Segment N X j S B)
    (run : Twos X 2) : Progress N Y := by
  obtain ⟨P,_,smaller,auxiliary⟩ := pricedPredecessor (by omega : 32≤Y) phase odd book
  exact transportProgress smaller (Front4bShortTwosFollowup.afterEnoughTwos large
    (by omega : P<8*N) phase origin (Or.inr ⟨auxiliary,run⟩))

private theorem twosOfPair {X : Nat} (first : 3*X+1=4*step X)
    (last : 3*step X+1=4*step (step X)) : Twos X 2 := by
  intro i hi
  have small : i=0 ∨ i=1 := by omega
  rcases small with rfl | rfl
  · exact first
  · exact last

private theorem atMostTwo {b : Nat} (live : 1≤b) (bound : ¬4≤b) (notThree : b≠3) :
    b=1 ∨ b=2 := by omega

private theorem isOne {b : Nat} (live : 1≤b) (bound : ¬3≤b) (notTwo : b≠2) : b=1 := by
  omega

/-- Exhaustive physical split at the first return after V. The second
    return is consumed when strong enough, or starts the two-dose rule. -/
theorem fromV {N Y X j S B : Nat} (large : 32≤N) (yLow : 7*N<Y) (yHigh : Y<8*N)
    (xLow : 8*N<X) (xHigh : X<9*N) (phase : X%9=2) (odd : X%2=1)
    (book : 2048*X=2187*Y+3223) (origin : Segment N X j S B) :
    Progress N Y ∨ WeakPair X := by
  have xp : 0<X := by omega
  have capTen : X<10*N := by clear book phase odd; omega
  have capFourteen : X<14*N := by clear book phase odd; omega
  have relative : 16*X≤27*Y+23 := by clear phase odd; omega
  obtain ⟨a,alive,af⟩ := P5R3S5.actual_step_factor X odd
  have first := P5R3S5.step_segment X a xp odd alive af
  by_cases strong : 3≤a
  · obtain ⟨history,below,out⟩ := afterStrong large yLow xLow capFourteen
      phase origin first strong
    exact Or.inl (out.elim Or.inl (fun g => Or.inr ⟨_,_,_,_,below,history,g⟩))
  obtain ⟨b,blive,bf⟩ := P5R3S5.actual_step_factor (step X) (step_odd X)
  have next := P5R3S5.step_segment _ b (step_pos X) (step_odd X) blive bf
  by_cases one : a=1
  · subst a
    by_cases three : b=3
    · subst b
      have tail : Segment X (step (step X)) 2 4 5 := compose first next
      obtain ⟨history,below,guard⟩ := afterOneThree large yHigh xLow
        relative origin tail
      exact Or.inl (Or.inr ⟨_,_,_,_,below,history,guard⟩)
    by_cases deep : 4≤b
    · have tail : Segment X (step (step X)) 2 (1+b) 5 := compose first next
      obtain ⟨_,out⟩ := afterNarrowPaidPair large yLow capTen
        (by decide : 5≤7) xp odd origin tail (by omega)
      exact Or.inl (Or.inl out)
    exact Or.inr ⟨1,b,Or.inl ⟨rfl,atMostTwo blive deep three⟩,first,next⟩
  have two : a=2 := by omega
  subst a
  by_cases strongNext : 3≤b
  · have tail : Segment X (step (step X)) 2 (2+b) 7 := compose first next
    obtain ⟨_,out⟩ := afterNarrowPaidPair large yLow capTen
      (by decide : 7≤7) xp odd origin tail (by omega)
    exact Or.inl (Or.inl out)
  by_cases twoNext : b=2
  · subst b
    have twice : Twos X 2 := twosOfPair af bf
    exact Or.inl (fromTwoTwos large yHigh yLow phase odd book origin twice)
  exact Or.inr ⟨2,b,Or.inr ⟨rfl,isOne blive strongNext twoNext⟩,first,next⟩

theorem allV (g : Nat) : Progress (original (entry g)) (firstCut (entry g)) ∨ WeakPair (V g) := by
  obtain ⟨large,low,high,_,_,_⟩ := firstCutHistory (entry g)
  obtain ⟨xl,xh,phase,odd,book,history⟩ := vHistory g
  exact fromV large (by omega) high xl xh phase odd book history

end CollatzCharacterBridge.Front4bFirstOverrun
