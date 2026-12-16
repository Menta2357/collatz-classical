import Q81RunTwoFrontier

namespace CollatzCharacterBridge.Q81HighTwo

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open A2LongDosePhysicalWordBridge (twos_segment_of_word twos_ledger_of_word)
open A2FirstCrossingFusion (Paid)
open Front4bB8Weak (Outcome consumeUnderThree)

set_option maxHeartbeats 850000
set_option maxRecDepth 14000

def doseCost (R C d : Nat) : Nat := 3^d*(3*C+2^R)+2^(R+2)*(4^d-3^d)
def exitCost (R C d : Nat) : Nat := 3*doseCost R C d+2^(R+2+2*d)

def Lower (N X j S B : Nat) : Prop :=
  ∃ Q k R C, Segment X Q k R C ∧
    Segment N Q (j+k) (S+R) (3^k*B+2^S*C) ∧
    Q<X ∧ B8ExactBalance.covers X k R C ∧ Outcome N X

/-- B8 entry from the physical weak exit. For long banks the same
low history returns to the protected band, or had already crossed X. -/
def WeakReturn (N X Z P j S B k R C : Nat) : Prop :=
  ∃ d Y, d<5 ∧ Twos P d ∧ Segment (orbit P d) Y 1 1 1 ∧
    Segment X Y (k+1+d+1) (R+2+2*d+1) (exitCost R C d) ∧
    Segment N Y (j+(k+1+d+1)) (S+(R+2+2*d+1))
      (3^(k+1+d+1)*B+2^S*exitCost R C d) ∧
    Front4bB8Debt.Admitted N Y ∧ (2≤d → Y<4*N) ∧ (1≤d → Y<Z) ∧
    (1≤d → Front4bB8Debt.Admitted N Z → Y-N<Z-N)

def HighThree (N X P j S B k R C : Nat) : Prop :=
  ∃ Q, 4*N+1≤P ∧ Segment P Q 1 3 1 ∧ X<Q ∧ Q<2*N ∧ Q%9=5 ∧
    Segment X Q (k+1+1) (R+2+3) (exitCost R C 0) ∧
    Segment N Q (j+(k+1+1)) (S+(R+2+3))
      (3^(k+1+1)*B+2^S*exitCost R C 0)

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

private theorem fromDose {X Z P k R C d : Nat}
    (toZ : Segment X Z k R C) (intoP : Segment Z P 1 2 1)
    (run : Twos P d) (positive : 0<P) (odd : P%2=1) :
    Segment X (orbit P d) (k+1+d) (R+2+2*d) (doseCost R C d) := by
  have full := compose (compose toZ intoP) (twos_segment_of_word positive odd run)
  simpa only [doseCost,Nat.pow_one,Nat.mul_one] using full

private theorem fromExit {X P Y k R C d a : Nat}
    (lead : Segment X (orbit P d) (k+1+d) (R+2+2*d) (doseCost R C d))
    (out : Segment (orbit P d) Y 1 a 1) :
    Segment X Y (k+1+d+1) (R+2+2*d+a) (exitCost R C d) := by
  simpa only [exitCost,Nat.pow_one,Nat.mul_one] using compose lead out

private theorem afterFiveLower {N X P V A : Nat} (large : 2048≤N) (pivot : 9*N<8*X)
    (height : 2*P≤9*N) (mono : A≤V) (book : 1024*V=243*P+781) : A<X := by
  have scale : 2048*A≤2187*N+1562 := calc
    _ ≤ 2048*V := Nat.mul_le_mul_left _ mono
    _ = 2*(1024*V) := by omega
    _ = 243*(2*P)+1562 := by rw [book]; omega
    _ ≤ 243*(9*N)+1562 := Nat.add_le_add_right (Nat.mul_le_mul_left 243 height) _
    _ = _ := by simp only [←Nat.mul_assoc,Nat.reduceMul]
  clear book mono height
  omega

private theorem secondDoseReturn {N P V A Y : Nat} (large : 2048≤N)
    (height : 2*P≤9*N) (mono : A≤V) (book : 16*V=9*P+7)
    (out : 2*Y=3*A+1) : Y<4*N := by
  have scaled : 32*Y≤27*P+37 := by omega
  clear book out mono
  omega

private theorem firstDoseRank {Z P V A Y : Nat} (large : 2048≤Z)
    (first : 4*P=3*Z+1) (mono : A≤V) (book : 4*V=3*P+1)
    (out : 2*Y=3*A+1) : Y<Z := by
  have scaled : 8*Y≤9*P+7 := by omega
  clear book out mono
  omega

/-- The maximal two-run after the high exit's valuation two. The
only unfunded strong leaf ends in valuation three at the first P. -/
theorem classify {N X Z P j S B k R C : Nat}
    (large : 2048≤N) (pivotLower : 9*N<8*X) (pivotUpper : 6*X<7*N)
    (high : 4*N≤Z) (cap : Z<6*N)
    (origin : Segment N X j S B) (toZ : Segment X Z k R C)
    (intoP : Segment Z P 1 2 1) :
    Paid N ∨ Lower N X j S B ∨ WeakReturn N X Z P j S B k R C ∨
      HighThree N X P j S B k R C := by
  have first : 4*P=3*Z+1 := intoP.book
  have pHigh : 1<P := by omega
  have pHeight : 2*P≤9*N := by omega
  have pOdd : P%2=1 := by
    rw [←A2Header.physical_endpoint intoP.physical]
    exact step_odd _
  obtain ⟨d,a,run,live,other,edge⟩ := Q81RunTwoFrontier.firstOther P pHigh pOdd
  let A := orbit P d
  let Y := step A
  have phaseA : A%3=1 := dosePhase first run
  have lead := fromDose toZ intoP run (by omega) pOdd
  have histA := compose origin lead
  have aLeP : A≤P := doseMono (k:=0) run (by omega)
  have tail := fromExit (P:=P) (d:=d) lead edge
  have histY := compose origin tail
  by_cases long : 5≤d
  · have m := doseMono run long
    have fifth : 1024*orbit P 5=243*P+781 :=
      twos_ledger_of_word (fun i hi => run i (by omega) : Twos P 5)
    have below : A<X := afterFiveLower large pivotLower pHeight m fifth
    have positive : 0<A := orbit_pos _ (by omega) _
    have odd : A%2=1 := orbit_odd _ pOdd _
    exact Or.inr (Or.inl ⟨A,_,_,_,lead,histA,below,(B8ExactBalance.covers_iff lead).2 below,
      consumeUnderThree (by omega) below (by omega) positive odd histA⟩)
  by_cases strong : 3≤a
  · by_cases fourth : 4≤a
    · have bound : 16*Y≤3*A+1 := scaleEdge edge fourth
      have descend : Y<N := by omega
      exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos A,step_odd A,descend,histY⟩)
    by_cases fund : A<4*N+1
    · obtain ⟨wp,wo,wn,main,source,_⟩ :=
        A2SecondOne.quarter_capture histA fund strong edge.book.symm
      exact Or.inl (Or.inr ⟨_,_,_,_,_,_,_,_,wp,wo,wn,step_pos A,step_odd A,main,source⟩)
    have zero : d=0 := by
      by_cases dz : d=0
      · exact dz
      · have m := doseMono (k:=1) run (by omega)
        have dose : 4*orbit P 1=3*P+1 := (run 0 (by omega)).symm
        have mono : A≤orbit P 1 := m
        omega
    have thr : a=3 := by omega
    subst d
    subst a
    have identify : A=P := rfl
    have dyadic : 8*Y=3*A+1 := edge.book
    have above : X<Y := by omega
    have width : Y<2*N := by omega
    have modNine : Y%9=5 := by omega
    have pGuard : 4*N+1≤P := by omega
    have physical : Segment P Y 1 3 1 := edge
    have finalTail : Segment X Y (k+1+1) (R+2+3) (exitCost R C 0) := by
      simpa only [Nat.add_zero,Nat.mul_zero] using tail
    exact Or.inr (Or.inr (Or.inr ⟨Y,pGuard,physical,above,width,modNine,finalTail,
      compose origin finalTail⟩))
  have one : a=1 := by omega
  subst a
  have weak : 2*Y=3*A+1 := edge.book
  by_cases below : Y<N
  · exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos A,step_odd A,below,histY⟩)
  have yAbove : N≤Y := Nat.le_of_not_gt below
  have yWidth : Y<8*N := by omega
  have yPhase : Y%9=2 := by omega
  have inB8 : Front4bB8Debt.Admitted N Y := ⟨yAbove,yWidth,step_odd A,yPhase⟩
  have ret (m : 2≤d) : Y<4*N := by
    have mono := doseMono run m
    have dose : 16*orbit P 2=9*P+7 :=
      twos_ledger_of_word (fun i hi => run i (by omega) : Twos P 2)
    exact secondDoseReturn large pHeight mono dose weak
  have yUnder (m : 1≤d) : Y<Z := by
    have mono := doseMono run m
    have dose : 4*orbit P 1=3*P+1 := (run 0 (by omega)).symm
    exact firstDoseRank (by omega) first mono dose weak
  exact Or.inr (Or.inr (Or.inl ⟨d,Y,by omega,run,edge,tail,histY,inB8,ret,yUnder,
    fun m _ => Nat.sub_lt_sub_right yAbove (yUnder m)⟩))

/-- A physical unpriced leaf for the immediate quarter-source rule. -/
theorem threeFamily {t : Nat} (residue : t%256=122) :
    let N := Front4bRowC7.seed t
    let X := Front4bQ81C7Next.X t
    ∃ Z P, (∀ i<4, orbit X i<4*N) ∧ 4*N≤Z ∧ Z<6*N ∧
      Segment X Z 4 4 65 ∧ Segment Z P 1 2 1 ∧
      HighThree N X P 67 106 Front4bQ81C7Next.B67 4 4 65 := by
  let N := Front4bRowC7.seed t
  let X := Front4bQ81C7Next.X t
  obtain ⟨large,above,cap,_,origin⟩ := Front4bQ81C7Next.pivotHistory t
  have largeN : 2048≤N := large
  have capX : 6*X<7*N := cap
  have floor : 9*N<8*X := by
    have old : 2^106*X=3^67*N+Front4bQ81C7Next.B67 := origin.book
    simp only [Nat.reducePow] at old
    omega
  have congr : X%1024=799 := by
    rw [show X=Front4bQ81C7Next.X t by rfl,Front4bQ81C7Next.xAffine t]
    omega
  let Z := (81*X+65)/16
  let P := (243*X+211)/64
  let Q := (729*X+697)/512
  have zRaw : 16*Z=81*X+65 ∧ Z%2=1 := by dsimp only [Z]; omega
  have pRaw : 64*P=243*X+211 ∧ P%2=1 := by dsimp only [P]; omega
  have qRaw : 512*Q=729*X+697 ∧ Q%2=1 := by dsimp only [Q]; omega
  have zHi : 4*N≤Z := by omega
  have zCap : Z<6*N := by omega
  have pHi : 4*N+1≤P := by omega
  have pCap : 2*P≤9*N := by omega
  have qHi : X<Q := by omega
  have qCap : Q<2*N := by omega
  have pBook : 4*P=3*Z+1 := by omega
  have qBook : 8*Q=3*P+1 := by omega
  have qPhase : Q%9=5 := by omega
  have zTail : Segment X Z 4 4 65 :=
    A2SecondSwitchWordCompiler.compile_word [1,1,1,1] (by omega) (by omega)
      (by omega) zRaw.2 (by simp [A2SecondSwitchWordCompiler.ValWord]) zRaw.1
  have pTail : Segment Z P 1 2 1 :=
    A2SecondSwitchWordCompiler.compile_word [2] (by omega) zRaw.2 (by omega) pRaw.2
      (by simp [A2SecondSwitchWordCompiler.ValWord]) pBook
  have qTail : Segment P Q 1 3 1 :=
    A2SecondSwitchWordCompiler.compile_word [3] (by omega) pRaw.2 (by omega) qRaw.2
      (by simp [A2SecondSwitchWordCompiler.ValWord]) qBook
  have full : Segment X Q (4+1+1) (4+2+3) (exitCost 4 65 0) :=
    compose (compose zTail pTail) qTail
  let u := (X+1)/32
  have xEq : 2^(4+1)*u-1=X := by dsimp only [u]; omega
  have up : 0<u := by dsimp only [u]; omega
  have ones := (FixedSourceRun.ones_prefix 4 u up).2
  rw [xEq] at ones
  have previous (i : Nat) (live : i<4) : orbit X i<4*N := by
    have run : FixedSourceRun.Ones X i := fun j hj => ones j (by omega)
    have book := (A2HalfAdaptive.ones_segment X i (by omega) (by omega) run).book
    have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases split with h|h|h|h <;> subst i <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at book <;> omega
  exact ⟨Z,P,previous,zHi,zCap,zTail,pTail,
    Q,pHi,qTail,qHi,qCap,qPhase,full,compose origin full⟩

end CollatzCharacterBridge.Q81HighTwo
