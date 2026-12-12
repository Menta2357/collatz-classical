import Q81GrowingTwo
import Q81HighConsumers

namespace CollatzCharacterBridge.Q81GrowingTwoAfterTwo

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open Q81RechargeHighTwo (High)
open Q81GrowingTwo (Settled)

set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

/-- After (2,1,2), only an immediate one or one extra two followed by one
above the B8 ceiling is left by the second bank. -/
def Residual (N H T j S B : Nat) : Prop :=
  (∃ Q, Segment T Q 1 1 1 ∧ Segment H Q 4 6 119 ∧
    Segment N Q (j+4) (S+6) (81*B+2^S*119) ∧ H<Q ∧ Q%27=20) ∨
  (∃ Q, Segment T Q 2 3 7 ∧ Segment H Q 5 8 485 ∧
    Segment N Q (j+5) (S+8) (243*B+2^S*485) ∧
    8*N≤Q ∧ Q<H ∧ Q%27=2 ∧ Q-N<H-N ∧ B8ExactBalance.covers H 5 8 485)

/-- A longer run of twos only decreases the cut at which the next exit
will be taken. -/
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

private theorem shortBank {x y : Nat} (positive : 0<x) (odd : x%2=1)
    (run : Twos x 1) (last : Segment (orbit x 1) y 1 1 1) :
    Segment x y 2 3 7 :=
  compose (A2LongDosePhysicalWordBridge.twos_segment_of_word positive odd run) last

private theorem longBounds {N H T A V Q : Nat} (big : 32≤N)
    (lo : 6*N≤H) (hi : H<9*N) (source : 32*T=27*H+29)
    (bound : A≤V) (prior : 16*V=9*T+7) (last : 2*Q=3*A+1) :
    Q<H ∧ Q<8*N := by omega

private theorem shortOne {N H T Q j S B : Nat} (big : 32≤N)
    (lo : 6*N≤H) (origin : Segment N H j S B)
    (initial : Segment H T 3 5 29) (localBook : Segment T Q 2 3 7) :
    Settled N H j S B ∨ Residual N H T j S B := by
  have whole : Segment H Q 5 8 485 := compose initial localBook
  have book : 256*Q=243*H+485 := whole.book
  have less : Q<H := by omega
  have ge : N≤Q := by omega
  have phase : Q%27=2 := by omega
  have qo : Q%2=1 := by
    rw [←A2Header.physical_endpoint localBook.physical]
    exact step_odd _
  have rank := Nat.sub_lt_sub_right ge less
  have saving := (B8ExactBalance.covers_iff whole).2 less
  by_cases within : Q<8*N
  · have admit : Front4bB8Debt.Admitted N Q := ⟨ge,within,qo,by omega⟩
    exact Or.inl ⟨Q,5,8,485,whole,compose origin whole,less,saving,
      Or.inr (Or.inl ⟨admit,rank⟩)⟩
  exact Or.inr (Or.inr ⟨Q,localBook,whole,compose origin whole,by omega,less,phase,rank,saving⟩)

private theorem shortZero {N H T Q j S B : Nat} (origin : Segment N H j S B)
    (initial : Segment H T 3 5 29) (last : Segment T Q 1 1 1) :
    Residual N H T j S B := by
  have whole : Segment H Q 4 6 119 := compose initial last
  have book : 64*Q=81*H+119 := whole.book
  exact Or.inl ⟨Q,last,whole,compose origin whole,by omega,by omega⟩

/-- Exhaust a second maximal bank after the physical word (2,1,2).
The comparison is still to H, the input to the whole connector.
A strong exit is consumed below 3N, and a one after at least two
additional twos settles in B8 or descends. -/
theorem consume_second_bank {N H T j S B : Nat} (big : 32≤N) (high : High N H)
    (origin : Segment N H j S B) (initial : Segment H T 3 5 29) :
    Settled N H j S B ∨ Residual N H T j S B := by
  have tBook : 32*T=27*H+29 := initial.book
  have to : T%2=1 := by
    rw [←A2Header.physical_endpoint initial.physical]
    exact step_odd _
  obtain ⟨lo,hi⟩ := high.1
  have tp : 0<T := by omega
  obtain ⟨d,a,run,live,other,edge⟩ := Q81RunTwoFrontier.firstOther T (by omega) to
  let A := orbit T d
  let Q := step A
  have bank := A2LongDosePhysicalWordBridge.twos_segment_of_word tp to run
  have tail := compose (compose initial bank) edge
  have full := compose origin tail
  have capA : A≤T := doseMono (i:=0) run (by omega)
  have pack (less : Q<H) (out : A2FirstCrossingFusion.Paid N ∨
      (Front4bB8Debt.Admitted N Q ∧ Q-N<H-N) ∨ A2CertifiedLanding.Landing N Q ∨
      Front4bB8Weak.Outcome N H) : Settled N H j S B :=
    ⟨Q,_,_,_,tail,full,less,(B8ExactBalance.covers_iff tail).2 less,out⟩
  by_cases strong : 3≤a
  · have price : 8*Q≤3*A+1 := scale edge strong
    have less : Q<H := by omega
    have cap : Q<3*N := by omega
    by_cases cheap : Q<N
    · exact Or.inl (pack less (Or.inl (Or.inl ⟨Q,_,_,_,step_pos A,step_odd A,cheap,full⟩)))
    by_cases pay : A<4*N+1
    · have before := compose (compose origin initial) bank
      have paid := Q81HighConsumers.pay_quarter before edge strong pay
      exact Or.inl (pack less (Or.inl (Or.inr paid)))
    by_cases a2 : Q<2*N+1
    · have land := A2CertifiedLanding.reduce_window_certified (by omega) full (step_pos A) (step_odd A) a2
      exact Or.inl (pack less (Or.inr (Or.inr (Or.inl land))))
    have weak := Front4bB8Weak.consumeUnderThree big less cap (step_pos A) (step_odd A) full
    exact Or.inl (pack less (Or.inr (Or.inr (Or.inr weak))))
  have one : a=1 := by omega
  subst a
  by_cases long : 2≤d
  · have bounds : A≤orbit T 2 := doseMono run long
    have sample : 16*orbit T 2=9*T+7 :=
      A2LongDosePhysicalWordBridge.twos_ledger_of_word
        (fun i hi => run i (by omega) : Twos T 2)
    have yBook : 2*Q=3*A+1 := edge.book
    have lastDose := run (d-1) (by omega)
    rw [show d-1+1=d by omega] at lastDose
    change 3*orbit T (d-1)+1=4*A at lastDose
    have phase : Q%9=2 := by omega
    obtain ⟨less,cap⟩ := longBounds big lo hi tBook bounds sample yBook
    by_cases paid : Q<N
    · exact Or.inl (pack less (Or.inl (Or.inl ⟨Q,_,_,_,step_pos A,step_odd A,paid,full⟩)))
    have ge : N≤Q := by omega
    exact Or.inl (pack less (Or.inr (Or.inl
      ⟨⟨ge,cap,step_odd A,phase⟩,Nat.sub_lt_sub_right ge less⟩)))
  by_cases short : d=1
  · have run1 : Twos T 1 := by simpa only [short] using run
    have last : Segment (orbit T 1) Q 1 1 1 := by simpa only [Q,A,short] using edge
    exact shortOne big lo origin initial (shortBank tp to run1 last)
  have zero : d=0 := by omega
  have last : Segment T Q 1 1 1 := by simpa only [Q,A,zero,orbit] using edge
  exact Or.inr (shortZero origin initial last)

end CollatzCharacterBridge.Q81GrowingTwoAfterTwo
