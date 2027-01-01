import Q81RechargeHighTwo
import Q81RunTwoFrontier

namespace CollatzCharacterBridge.Q81GrowingTwo

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open A2FirstCrossingFusion (Paid)
open A2CertifiedLanding (Landing)
open Q81RechargeHighTwo (High)

set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

/-- A physical cut below the current high pivot, with both its local book
and its composed book from the unchanged seed. -/
def Settled (N H j S B : Nat) : Prop :=
  ∃ Q k D C, Segment H Q k D C ∧
    Segment N Q (j+k) (S+D) (3^k*B+2^S*C) ∧ Q<H ∧
    B8ExactBalance.covers H k D C ∧
    (Paid N ∨ (Front4bB8Debt.Admitted N Q ∧ Q-N<H-N) ∨
      Landing N Q ∨ Front4bB8Weak.Outcome N H)

/-- The only cases left by this dispatch are physical continuations of
the expanding pair with next valuation one or two. -/
def WeakPair (N H j S B : Nat) : Prop :=
  ∃ V Q b, 1≤b ∧ b≤2 ∧ Segment H V 2 3 7 ∧ Segment V Q 1 b 1 ∧
    Segment H Q 3 (3+b) 29 ∧ Segment N Q (j+3) (S+(3+b)) (27*B+2^S*29) ∧
    H<V ∧ 8*V<81*N ∧ V%27=20 ∧
    (b=1 → 10*N<Q ∧ Q%27=17) ∧
    (b=2 → Q<H ∧ Q%27=22)

/-- A valuation-two bank is monotone from its beginning, though the
following valuation-one edge need not be. -/
private theorem doseMono {x d i : Nat} (run : Twos x d) (before : i≤d) :
    orbit x d≤orbit x i := by
  induction d with
  | zero =>
    have eq : i=0 := by omega
    exact eq.symm ▸ Nat.le_refl _
  | succ d ih =>
    by_cases atEnd : i=d+1
    · exact atEnd.symm ▸ Nat.le_refl _
    · have edge := run d (by omega)
      have weak : orbit x (d+1)≤orbit x d := by omega
      exact Nat.le_trans weak (ih (fun k hk => run k (by omega)) (by omega))

private theorem scale {x y a b : Nat} (edge : Segment x y 1 a 1) (bound : b≤a) :
    2^b*y≤3*x+1 := by
  rw [←edge.book]
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound)

private theorem next (x : Nat) (xp : 0<x) (xo : x%2=1) :
    ∃ a, 1≤a ∧ Segment x (step x) 1 a 1 := by
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor x xo
  exact ⟨a,live,P5R3S5.step_segment x a xp xo live factor⟩

private theorem packCut {N H Q j S B k D C : Nat} (origin : Segment N H j S B)
    (tail : Segment H Q k D C) (less : Q<H)
    (output : Paid N ∨ (Front4bB8Debt.Admitted N Q ∧ Q-N<H-N) ∨
      Landing N Q ∨ Front4bB8Weak.Outcome N H) : Settled N H j S B :=
  ⟨Q,k,D,C,tail,compose origin tail,less,(B8ExactBalance.covers_iff tail).2 less,output⟩

/-- Read the first true valuation after the expanding pair. A three
restores B8, a four lands in A2, and five or more descends below N. -/
theorem consume_pair {N H V j S B : Nat} (big : 32≤N) (high : High N H)
    (origin : Segment N H j S B) (pair : Segment H V 2 3 7) :
    Settled N H j S B ∨ WeakPair N H j S B := by
  have pairBook : 8*V=9*H+7 := pair.book
  have vo : V%2=1 := by
    rw [←A2Header.physical_endpoint pair.physical]
    exact step_odd _
  obtain ⟨⟨lo,hi⟩,phase⟩ := high
  obtain ⟨b,live,last⟩ := next V (by omega) vo
  let Q := step V
  have tail : Segment H Q 3 (3+b) 29 := compose pair last
  have full := compose origin tail
  by_cases strong : 5≤b
  · have bound : 32*Q≤3*V+1 := scale last strong
    have low : Q<N := by omega
    exact Or.inl (packCut origin tail (by omega)
      (Or.inl (Or.inl ⟨Q,_,_,_,step_pos V,step_odd V,low,full⟩)))
  by_cases fourth : b=4
  · have bound : 16*Q≤3*V+1 := scale (b:=4) last (by omega)
    have cap : Q<2*N+1 := by omega
    have land := A2CertifiedLanding.reduce_window_certified (by omega) full (step_pos V) (step_odd V) cap
    exact Or.inl (packCut origin tail (by omega) (Or.inr (Or.inr (Or.inl land))))
  by_cases third : b=3
  · subst b
    obtain ⟨_,_,admit,cap,rank,_⟩ := Q81RechargeHighTwo.two_one_three
      (N:=N) ⟨lo,hi⟩ origin pair last
    exact Or.inl (packCut origin tail (by omega) (Or.inr (Or.inl ⟨admit,rank⟩)))
  have weak : b≤2 := by omega
  have vPhase : V%27=20 := by omega
  refine Or.inr ⟨V,Q,b,live,weak,pair,last,tail,full,by omega,by omega,vPhase,?_,?_⟩
  · intro one
    have book : 2*Q=3*V+1 := by simpa only [one,Nat.pow_one] using last.book
    omega
  · intro two
    have book : 4*Q=3*V+1 := by simpa only [two,Nat.reducePow] using last.book
    omega

/-- Exhaust the genuine maximal bank after the first two. A one after
at least two total twos returns to B8 or descends. A strong exit lands
below three N and keeps the typed A2/frontier outcome. -/
theorem consume_first_two {N H P j S B : Nat} (big : 32≤N) (high : High N H)
    (origin : Segment N H j S B) (first : Segment H P 1 2 1) :
    Settled N H j S B ∨ WeakPair N H j S B := by
  have firstBook : 4*P=3*H+1 := first.book
  have po : P%2=1 := by
    rw [←A2Header.physical_endpoint first.physical]
    exact step_odd _
  obtain ⟨lo,hi⟩ := high.1
  obtain ⟨d,a,run,live,other,edge⟩ := Q81RunTwoFrontier.firstOther P (by omega) po
  let A := orbit P d
  let Q := step A
  have bank := A2LongDosePhysicalWordBridge.twos_segment_of_word (by omega : 0<P) po run
  have tail := compose (compose first bank) edge
  have full := compose origin tail
  have capA : A≤P := doseMono (i:=0) run (by omega)
  by_cases strong : 3≤a
  · have price : 8*Q≤3*A+1 := scale edge strong
    have less : Q<H := by omega
    have cap : Q<3*N := by omega
    by_cases cheap : Q<N
    · exact Or.inl (packCut origin tail less
        (Or.inl (Or.inl ⟨Q,_,_,_,step_pos A,step_odd A,cheap,full⟩)))
    by_cases a2 : Q<2*N+1
    · have land := A2CertifiedLanding.reduce_window_certified (by omega) full (step_pos A) (step_odd A) a2
      exact Or.inl (packCut origin tail less (Or.inr (Or.inr (Or.inl land))))
    have weak := Front4bB8Weak.consumeUnderThree big less cap (step_pos A) (step_odd A) full
    exact Or.inl (packCut origin tail less (Or.inr (Or.inr (Or.inr weak))))
  have one : a=1 := by omega
  subst a
  by_cases positive : 1≤d
  · have capA' : A≤orbit P 1 := doseMono run positive
    have sample : 3*P+1=4*orbit P 1 := run 0 (by omega)
    have yBook : 2*Q=3*A+1 := edge.book
    have lastDose := run (d-1) (by omega)
    rw [show d-1+1=d by omega] at lastDose
    change 3*orbit P (d-1)+1=4*A at lastDose
    have phase : Q%9=2 := by omega
    have less : Q<H := by omega
    have cap : Q<8*N := by omega
    by_cases cheap : Q<N
    · exact Or.inl (packCut origin tail less
        (Or.inl (Or.inl ⟨Q,_,_,_,step_pos A,step_odd A,cheap,full⟩)))
    have ge : N≤Q := by omega
    have admit : Front4bB8Debt.Admitted N Q := ⟨ge,cap,step_odd A,phase⟩
    exact Or.inl (packCut origin tail less (Or.inr (Or.inl
      ⟨admit,Nat.sub_lt_sub_right ge less⟩)))
  have zero : d=0 := by omega
  have last : Segment P Q 1 1 1 := by simpa only [Q,A,zero,orbit] using edge
  exact consume_pair big high origin (show Segment H Q 2 3 7 from compose first last)

end CollatzCharacterBridge.Q81GrowingTwo
