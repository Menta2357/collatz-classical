import Q81HighTwo

namespace CollatzCharacterBridge.Q81OverflowTwo

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open A2LongDosePhysicalWordBridge (twos_segment_of_word twos_ledger_of_word)
open A2FirstCrossingFusion (Paid)
open Front4bB8Weak (Outcome consumeUnderThree)
open Q81HighTwo (doseCost exitCost Lower)

set_option maxHeartbeats 950000
set_option maxRecDepth 15000

def WithBooks (N X j S B Y k R C : Nat) : Prop :=
  Segment X Y k R C ∧ Segment N Y (j+k) (S+R) (3^k*B+2^S*C)

/-- The odd end of the maximal bank. The shortest bank can still
overflow at nine N. Longer banks obtain the indicated smaller bands. -/
def WeakEnd (N X Z P j S B k R C : Nat) : Prop :=
  ∃ d Y, d<7 ∧ Twos P d ∧ Segment (orbit P d) Y 1 1 1 ∧
    WithBooks N X j S B Y (k+1+d+1) (R+2+2*d+1) (exitCost R C d) ∧
    N≤Y ∧ Y%2=1 ∧ Y%9=2 ∧
    (Y<8*N → Front4bB8Debt.Admitted N Y) ∧
    (1≤d → Y<Z ∧ Y<8*N) ∧ (2≤d → Y<6*N) ∧
    (d=0 → (9*N≤Y ↔ 8*N≤Z))

/-- The outstanding valuation-three end has a genuine unaffordable
quarter cut and at most one extra two. -/
def StrongEnd (N X P j S B k R C : Nat) : Prop :=
  ∃ d Y, d≤1 ∧ Twos P d ∧ 4*N+1≤orbit P d ∧
    Segment (orbit P d) Y 1 3 1 ∧ Y<4*N ∧ Y%9=5 ∧
    WithBooks N X j S B Y (k+1+d+1) (R+2+2*d+3) (exitCost R C d)

/-- The only unconsumed short valuation-four continuation lands in
B8 along the physical word (2,4,1). -/
def FourOne (N X Z P j S B k R C : Nat) : Prop :=
  ∃ Q Y, X≤Q ∧ Segment P Q 1 4 1 ∧ Segment Q Y 1 1 1 ∧
    Segment Z Y 3 7 85 ∧ WithBooks N X j S B Y (k+3) (R+7) (27*C+2^R*85) ∧
    Front4bB8Debt.Admitted N Y ∧ Y<2*N

private theorem next {x : Nat} (positive : 0<x) (odd : x%2=1) :
    ∃ a, 1≤a ∧ Segment x (step x) 1 a 1 := by
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor x odd
  exact ⟨a,live,P5R3S5.step_segment x a positive odd live factor⟩

private theorem doseMono {z d k : Nat} (run : Twos z d) (h : k≤d) :
    orbit z d≤orbit z k := by
  induction d with
  | zero =>
    have zero : k=0 := by omega
    rw [zero]
    exact Nat.le_refl _
  | succ d ih =>
    by_cases last : k=d+1
    · rw [last]
      exact Nat.le_refl _
    · have edge := run d (by omega)
      have weak : orbit z (d+1)≤orbit z d := by omega
      exact Nat.le_trans weak (ih (fun i hi => run i (by omega)) (by omega))

private theorem scaleEdge {x y a b : Nat} (edge : Segment x y 1 a 1) (bound : b≤a) :
    2^b*y≤3*x+1 := by
  have book : 2^a*y=3*x+1 := edge.book
  rw [←book]
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound)

private theorem dosePhase {Z P d : Nat} (first : 4*P=3*Z+1) (run : Twos P d) :
    orbit P d%3=1 := by
  cases d with
  | zero =>
    change P%3=1
    omega
  | succ d =>
    have edge := run d (by omega)
    omega

private theorem afterSeven {N P V A : Nat} (large : 2048≤N) (cap : 4*P≤27*N)
    (mono : A≤V) (book : 16384*V=2187*P+14197) : A<N := by
  have scaled : 65536*A≤59049*N+56788 := calc
    _ ≤ 65536*V := Nat.mul_le_mul_left _ mono
    _ = 4*(16384*V) := by omega
    _ = 2187*(4*P)+56788 := by rw [book]; omega
    _ ≤ 2187*(27*N)+56788 := Nat.add_le_add_right (Nat.mul_le_mul_left 2187 cap) _
    _ = _ := by simp only [←Nat.mul_assoc,Nat.reduceMul]
  clear cap mono book
  omega

private theorem returnOneBank {N Z P A V Y : Nat} (large : 2048≤N) (zHigh : 6*N≤Z) (zCap : Z<9*N)
    (first : 4*P=3*Z+1) (mono : A≤V) (dose : 4*V=3*P+1)
    (exit : 2*Y=3*A+1) : Y<Z ∧ Y<8*N := by
  have scaled : 8*Y≤9*P+7 := by omega
  clear mono dose exit
  omega

private theorem returnTwoBank {N P A V Y : Nat} (large : 2048≤N) (cap : 4*P≤27*N)
    (mono : A≤V) (dose : 16*V=9*P+7) (exit : 2*Y=3*A+1) : Y<6*N := by
  have scaled : 32*Y≤27*P+37 := by omega
  clear dose exit mono
  omega

private theorem fourAtBank {N P A V Y : Nat} (large : 2048≤N) (cap : 4*P≤27*N)
    (mono : A≤V) (dose : 4*V=3*P+1) (exit : 16*Y≤3*A+1) : Y<N := by
  have scaled : 64*Y≤9*P+7 := by omega
  clear dose exit mono
  omega

private theorem bankBelowFour {N P A V : Nat} (large : 2048≤N) (cap : 4*P≤27*N)
    (mono : A≤V) (dose : 16*V=9*P+7) : A<4*N := by
  omega

private theorem lower {N X Q j S B k R C : Nat}
    (large : 2048≤N) (xCap : 6*X<7*N) (below : Q<X)
    (positive : 0<Q) (odd : Q%2=1)
    (origin : Segment N X j S B) (tail : Segment X Q k R C) : Lower N X j S B := by
  have all := compose origin tail
  exact ⟨Q,_,_,_,tail,all,below,(B8ExactBalance.covers_iff tail).2 below,
    consumeUnderThree (by omega) below (by omega) positive odd all⟩

private theorem shortFour {N X Z P Y j S B k R C : Nat}
    (large : 2048≤N) (sameSeed : N<X) (xCap : 6*X<7*N)
    (zCap : Z<9*N)
    (origin : Segment N X j S B) (toZ : Segment X Z k R C)
    (intoP : Segment Z P 1 2 1) (four : Segment P Y 1 4 1) :
    Paid N ∨ Lower N X j S B ∨ FourOne N X Z P j S B k R C := by
  have yp : 0<Y := by rw [←A2Header.physical_endpoint four.physical]; exact step_pos _
  have yo : Y%2=1 := by rw [←A2Header.physical_endpoint four.physical]; exact step_odd _
  have ZY : Segment Z Y 2 6 7 := compose intoP four
  have tight : 64*Y=9*Z+7 := ZY.book
  by_cases below : Y<X
  · exact Or.inr (Or.inl (lower large xCap below yp yo origin (compose toZ ZY)))
  obtain ⟨b,live,last⟩ := next yp yo
  let Q := step Y
  by_cases strong : 2≤b
  · have qUpper : 4*Q≤3*Y+1 := scaleEdge last strong
    have low : Q<N := by omega
    have all := compose origin (compose (compose toZ ZY) last)
    exact Or.inl (Or.inl ⟨Q,_,_,_,step_pos Y,step_odd Y,low,all⟩)
  have one : b=1 := by omega
  subst b
  have tail : Segment Z Q 3 7 85 := compose ZY last
  have qBook : 128*Q=27*Z+85 := tail.book
  have qLower : N≤Q := by
    have out : 2*Q=3*Y+1 := last.book
    omega
  have qWidth : Q<2*N := by omega
  have yPhase : Y%3=1 := by
    have book : 16*Y=3*P+1 := four.book
    omega
  have qPhase : Q%9=2 := by
    have out : 2*Q=3*Y+1 := last.book
    omega
  have full : Segment X Q (k+3) (R+7) (27*C+2^R*85) := compose toZ tail
  exact Or.inr (Or.inr ⟨Y,Q,by omega,four,last,tail,⟨full,compose origin full⟩,
    ⟨qLower,by omega,step_odd Y,qPhase⟩,qWidth⟩)

/-- Exact consequences of a valuation-two edge following the first
overflow in [6N,9N). The original book and every local tail are retained. -/
theorem classify {N X Z P j S B k R C : Nat}
    (large : 2048≤N) (sameSeed : N<X) (xCap : 6*X<7*N)
    (zHigh : 6*N≤Z) (zCap : Z<9*N)
    (origin : Segment N X j S B) (toZ : Segment X Z k R C)
    (intoP : Segment Z P 1 2 1) :
    Paid N ∨ Lower N X j S B ∨ WeakEnd N X Z P j S B k R C ∨
      StrongEnd N X P j S B k R C ∨ FourOne N X Z P j S B k R C := by
  have first : 4*P=3*Z+1 := intoP.book
  have cap : 4*P≤27*N := by omega
  have pOdd : P%2=1 := by
    rw [←A2Header.physical_endpoint intoP.physical]
    exact step_odd _
  have pHigh : 1<P := by omega
  obtain ⟨d,a,run,live,other,edge⟩ := Q81RunTwoFrontier.firstOther P pHigh pOdd
  let A := orbit P d
  let Y := step A
  have phaseA : A%3=1 := dosePhase first run
  have lead : Segment X A (k+1+d) (R+2+2*d) (doseCost R C d) := by
    simpa only [doseCost,Nat.pow_one,Nat.mul_one] using
      compose (compose toZ intoP) (twos_segment_of_word (by omega : 0<P) pOdd run)
  have histA := compose origin lead
  have aLeP : A≤P := doseMono (k:=0) run (by omega)
  have tail : Segment X Y (k+1+d+1) (R+2+2*d+a) (exitCost R C d) := by
    simpa only [exitCost,Nat.pow_one,Nat.mul_one] using compose lead edge
  have histY := compose origin tail
  by_cases long : 7≤d
  · have mono := doseMono run long
    have seventh : 16384*orbit P 7=2187*P+14197 :=
      twos_ledger_of_word (fun i hi => run i (by omega) : Twos P 7)
    have low : A<N := afterSeven large cap mono seventh
    exact Or.inl (Or.inl ⟨A,_,_,_,orbit_pos _ (by omega) _,orbit_odd _ pOdd _,low,histA⟩)
  by_cases smaller : A<X
  · have positive : 0<A := orbit_pos _ (by omega) _
    have odd : A%2=1 := orbit_odd _ pOdd _
    exact Or.inr (Or.inl (lower large xCap smaller positive odd origin lead))
  by_cases strong : 3≤a
  · by_cases fifth : 5≤a
    · have bound : 32*Y≤3*A+1 := scaleEdge edge fifth
      have low : Y<N := by omega
      exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos A,step_odd A,low,histY⟩)
    by_cases fourth : 4≤a
    · by_cases zero : d=0
      · have a4 : a=4 := by omega
        subst a
        subst d
        rcases shortFour large sameSeed xCap zCap origin toZ intoP edge with paid|lo|remaining
        · exact Or.inl paid
        · exact Or.inr (Or.inl lo)
        · exact Or.inr (Or.inr (Or.inr (Or.inr remaining)))
      · have mono := doseMono (k:=1) run (by omega)
        have firstDose : 4*orbit P 1=3*P+1 := (run 0 (by omega)).symm
        have bound : 16*Y≤3*A+1 := scaleEdge edge fourth
        have low : Y<N := fourAtBank large cap mono firstDose bound
        exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos A,step_odd A,low,histY⟩)
    have a3 : a=3 := by omega
    subst a
    by_cases fund : A<4*N+1
    · obtain ⟨wp,wo,wn,main,source,_⟩ :=
        A2SecondOne.quarter_capture histA fund strong edge.book.symm
      exact Or.inl (Or.inr ⟨_,_,_,_,_,_,_,_,wp,wo,wn,step_pos A,step_odd A,main,source⟩)
    have dShort : d≤1 := by
      by_cases ds : d≤1
      · exact ds
      · have mono := doseMono (k:=2) run (by omega)
        have secondDose : 16*orbit P 2=9*P+7 :=
          twos_ledger_of_word (fun i hi => run i (by omega) : Twos P 2)
        have cut := bankBelowFour large cap mono secondDose
        omega
    have yBook : 8*Y=3*A+1 := edge.book
    have yWidth : Y<4*N := by omega
    have yPhase : Y%9=5 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨d,Y,dShort,run,by omega,edge,yWidth,yPhase,tail,histY⟩)))
  have one : a=1 := by omega
  subst a
  have exit : 2*Y=3*A+1 := edge.book
  by_cases low : Y<N
  · exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos A,step_odd A,low,histY⟩)
  have yPos : N≤Y := Nat.le_of_not_gt low
  have yPhase : Y%9=2 := by omega
  have ret1 (dLive : 1≤d) : Y<Z ∧ Y<8*N := by
    have mono := doseMono run dLive
    have firstDose : 4*orbit P 1=3*P+1 := (run 0 (by omega)).symm
    exact returnOneBank large zHigh zCap first mono firstDose exit
  have ret2 (dLive : 2≤d) : Y<6*N := by
    have mono := doseMono run dLive
    have secondDose : 16*orbit P 2=9*P+7 :=
      twos_ledger_of_word (fun i hi => run i (by omega) : Twos P 2)
    exact returnTwoBank large cap mono secondDose exit
  have threshold (zero : d=0) : 9*N≤Y ↔ 8*N≤Z := by
    have eq : A=P := by dsimp only [A]; rw [zero]; rfl
    rw [eq] at exit
    omega
  exact Or.inr (Or.inr (Or.inl ⟨d,Y,by omega,run,edge,⟨tail,histY⟩,yPos,
    step_odd A,yPhase,(fun width => ⟨yPos,width,step_odd A,yPhase⟩),ret1,ret2,threshold⟩))

end CollatzCharacterBridge.Q81OverflowTwo
