import Q81ProtectedActivation
import Q81RunTwoFrontier

namespace CollatzCharacterBridge.Q81HighConsumers

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (Descended Landing PaidMeeting)
open A2FirstCrossingFusion (Paid)
open Front4bB8Weak (Outcome consumeUnderThree)
open Front4bB8Debt (Admitted)
open Q81NoLowCycle (LowPath)

set_option maxHeartbeats 900000
set_option maxRecDepth 15000

/-- A strict cut below the original pivot. All clocks keep their original seed. -/
def Strict (N X : Nat) : Prop :=
  ∃ q k S C j R B, B8ExactBalance.covers X k S C ∧ q<X ∧
    Segment X q k S C ∧ Segment N q j R B ∧ Outcome N X

theorem physical_next (y : Nat) (live : 0<y) (odd : y%2=1) :
    ∃ a, 1≤a ∧ Segment y (step y) 1 a 1 := by
  obtain ⟨a,pos,book⟩ := P5R3S5.actual_step_factor y odd
  exact ⟨a,pos,P5R3S5.step_segment y a live odd pos book⟩

private theorem point {y q a : Nat} (edge : Segment y q 1 a 1) :
    0<q ∧ q%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem upperAt {y q k S C R : Nat} (path : Segment y q k S C) (h : R≤S) :
    2^R*q≤3^k*y+C := by
  rw [←path.book]
  exact Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h)

private theorem fromStrict {N X Z q j R B k S C l T E : Nat} (large : 32≤N)
    (height : X<3*N) (origin : Segment N Z j R B)
    (localPast : Segment X Z k S C) (localNext : Segment Z q l T E)
    (lower : q<X) (pos : 0<q) (odd : q%2=1) : Strict N X := by
  have full := compose origin localNext
  have localAll := compose localPast localNext
  exact ⟨q,_,_,_,_,_,_,(B8ExactBalance.covers_iff localAll).2 lower,lower,
    localAll,full,consumeUnderThree large lower (by omega) pos odd full⟩

/-- When the first frontier takes another one, the next valuation at
least five already gives a descent under the same seed. -/
theorem one_strong_descent {N Z Y Q j S B a : Nat} (large : 32≤N) (cap : Z<6*N)
    (origin : Segment N Z j S B) (one : Segment Z Y 1 1 1)
    (last : Segment Y Q 1 a 1) (strong : 5≤a) : Descended N := by
  have tail : Segment Z Q 2 (1+a) 5 := compose one last
  have bound := upperAt tail (show 6≤1+a by omega)
  change 64*Q≤9*Z+5 at bound
  have bits := point last
  exact ⟨Q,_,_,_,bits.1,bits.2,by omega,compose origin tail⟩

/-- A one then a four always reaches the A2 window. The exact
height guard upgrades it to a strict cut under X. -/
theorem one_four {N X Z Y Q j S B k R C : Nat} (large : 32≤N) (cap : Z<6*N)
    (window : X<3*N) (origin : Segment N Z j S B) (pre : Segment X Z k R C)
    (one : Segment Z Y 1 1 1) (last : Segment Y Q 1 4 1) :
    Segment Z Q 2 5 5 ∧ Segment N Q (j+2) (S+5) (9*B+2^S*5) ∧
    Landing N Q ∧ (9*Z+5<32*X → Strict N X) := by
  have tail : Segment Z Q 2 5 5 := compose one last
  have hist := compose origin tail
  have book : 32*Q=9*Z+5 := tail.book
  have bits := point last
  exact ⟨tail,hist,A2CertifiedLanding.reduce_window_certified (by omega) hist
    bits.1 bits.2 (by omega),fun h => fromStrict large window origin pre tail
      (by omega) bits.1 bits.2⟩

/-- A physical one followed by three returns to B8 below the first
high cut, retaining the original rank comparison as a separate task. -/
theorem one_three {N Z Y Q j S B : Nat} (large : 32≤N) (base : 4*N≤Z) (cap : Z<6*N)
    (origin : Segment N Z j S B) (one : Segment Z Y 1 1 1) (last : Segment Y Q 1 3 1) :
    Segment Z Q 2 4 5 ∧ Segment N Q (j+2) (S+4) (9*B+2^S*5) ∧
    Admitted N Q ∧ Q<4*N ∧ Q-N<Z-N := by
  have tail : Segment Z Q 2 4 5 := compose one last
  have book : 16*Q=9*Z+5 := tail.book
  have bits := point last
  exact ⟨tail,compose origin tail,⟨by omega,by omega,bits.2,by omega⟩,
    by omega,Nat.sub_lt_sub_right (by omega) (by omega)⟩

/-- The immediate third valuation lands in the B8 phase when the
first frontier was reached by one. This alone compares with Z. -/
theorem three_reentry {N Z Q j S B : Nat} (large : 32≤N) (base : 4*N≤Z) (cap : Z<6*N)
    (phase : Z%3=2) (origin : Segment N Z j S B) (edge : Segment Z Q 1 3 1) :
    Segment N Q (j+1) (S+3) (3*B+2^S) ∧ Admitted N Q ∧
    3*N<2*Q ∧ 4*Q<9*N ∧ Q-N<Z-N := by
  have book : 8*Q=3*Z+1 := edge.book
  have bits := point edge
  have hist : Segment N Q (j+1) (S+3) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin edge
  exact ⟨hist,⟨by omega,by omega,bits.2,by omega⟩,by omega,by omega,
    Nat.sub_lt_sub_right (by omega) (by omega)⟩

/-- Quarter source at any strong edge within the protected window. -/
theorem pay_quarter {N y q j S B a : Nat} (origin : Segment N y j S B)
    (edge : Segment y q 1 a 1) (high : 3≤a) (price : y<4*N+1) :
    PaidMeeting N := by
  have endEq : step y=q := A2Header.physical_endpoint edge.physical
  subst q
  obtain ⟨p,o,small,main,aux,_⟩ := A2SecondOne.quarter_capture origin price high edge.book.symm
  exact ⟨_,_,_,_,_,_,_,_,p,o,small,step_pos _,step_odd _,main,aux⟩

/-- The third valuation followed by two physical doses has a precise
old-pivot test, and it always passes when Z≤5N. -/
theorem three_two_two {N X Z Q Y U j S B k R C : Nat}
    (large : 2048≤N) (xLow : 9*N<8*X) (xHigh : X<3*N)
    (origin : Segment N Z j S B) (pre : Segment X Z k R C)
    (three : Segment Z Q 1 3 1) (dose₁ : Segment Q Y 1 2 1) (dose₂ : Segment Y U 1 2 1) :
    Segment Z U 3 7 65 ∧ Segment N U (j+3) (S+7) (27*B+2^S*65) ∧
    (27*Z+65<128*X → Strict N X) ∧ (Z≤5*N → Strict N X) := by
  have tail : Segment Z U 3 7 65 := compose (compose three dose₁) dose₂
  have book : 128*U=27*Z+65 := tail.book
  have bits := point dose₂
  have finish (price : 27*Z+65<128*X) : Strict N X :=
    fromStrict (by omega) xHigh origin pre tail (by omega) bits.1 bits.2
  exact ⟨tail,compose origin tail,finish,fun h => finish (by omega)⟩

private theorem paid_after_ones {N V j S B r a : Nat} (history : Segment N V j S B)
    (live : 0<V) (odd : V%2=1) (price : V<2*N+1)
    (run : FixedSourceRun.Ones V (r+1)) (high : 3≤a)
    (exit : Segment (orbit V (r+1)) (orbit V (r+2)) 1 a 1) :
    PaidMeeting N := by
  obtain ⟨hp,ho,small,main,source⟩ :=
    A2HalfAdaptive.history_capture history live odd price run high exit.book.symm
  exact ⟨_,_,_,_,_,_,_,_,hp,ho,small,orbit_pos _ live _,orbit_odd _ odd _,main,source⟩

/-- Three consecutive ones ending at the first 4N frontier recover
an affordable historical source as soon as the break is strong. -/
theorem three_ones_capture {N V j S B a : Nat} (large : 32≤N)
    (history : Segment N V j S B) (live : 0<V) (odd : V%2=1)
    (run : FixedSourceRun.Ones V 3) (height : orbit V 3<6*N)
    (strong : 3≤a) (last : Segment (orbit V 3) (orbit V 4) 1 a 1) :
    PaidMeeting N := by
  have book : 8*orbit V 3=27*V+19 := (A2HalfAdaptive.ones_segment V 3 live odd run).book
  exact paid_after_ones (r:=2) history live odd (by omega) run strong last

theorem two_ones_capture {N V j S B a : Nat}
    (history : Segment N V j S B) (live : 0<V) (odd : V%2=1)
    (run : FixedSourceRun.Ones V 2) (price : 2*orbit V 2<9*N+7)
    (strong : 3≤a) (last : Segment (orbit V 2) (orbit V 3) 1 a 1) :
    PaidMeeting N := by
  have book : 4*orbit V 2=9*V+5 := (A2HalfAdaptive.ones_segment V 2 live odd run).book
  exact paid_after_ones (r:=1) history live odd (by omega) run strong last

/-- If Z has phase two modulo nine, the valuation-three reentry has
a low predecessor chain rooted at a multiple of three. It renews
injectivity of a subsequent all-low connector, locally at Q. -/
theorem three_low_root {Z Q : Nat} (live : 8<Z) (phase : Z%9=2)
    (edge : Segment Z Q 1 3 1) :
    ∃ v, v%3=0 ∧ Segment v Q 2 3 7 ∧ LowPath v 2 := by
  have zOdd : Z%2=1 := by
    have e : 8*Q=3*Z+1 := edge.book
    omega
  let v := (Z-2)/3
  let w := (Z-1)/4
  have book : 8*Q=3*Z+1 := edge.book
  have bits := point edge
  have first : 4*w=3*v+1 := by dsimp only [v,w]; omega
  have second : 2*Q=3*w+1 := by dsimp only [w]; omega
  have vo : v%2=1 := by dsimp only [v]; omega
  have wo : w%2=1 := by dsimp only [w]; omega
  have vp : 0<v := by dsimp only [v]; omega
  have wp : 0<w := by dsimp only [w]; omega
  have two : Segment v w 1 2 1 := compile_word [2] vp vo wp wo (by simp [ValWord]) first
  have one : Segment w Q 1 1 1 := compile_word [1] wp wo bits.1 bits.2 (by simp [ValWord]) second
  have tail : Segment v Q 2 3 7 := compose two one
  have mid : orbit v 1=w := A2Header.physical_endpoint two.physical
  have endpt : orbit v 2=Q := A2Header.physical_endpoint tail.physical
  refine ⟨v,by dsimp only [v]; omega,tail,?_⟩
  intro i hi
  by_cases zero : i=0
  · subst i
    change Q81NoLowCycle.LowEdge v (orbit v 1)
    rw [mid]
    exact Or.inr first
  have oneIndex : i=1 := by omega
  subst i
  rw [mid,endpt]
  exact Or.inl second

theorem renewed_no_low_repeat {Z Q n : Nat} (live : 8<Z) (phase : Z%9=2)
    (edge : Segment Z Q 1 3 1) (low : LowPath Q n) :
    ∀ i≤n, ∀ j≤n, orbit Q i=orbit Q j → i=j := by
  obtain ⟨v,root,path,anchor⟩ := three_low_root live phase edge
  have ends : orbit v 2=Q := A2Header.physical_endpoint path.physical
  have merged := Q81NoLowCycle.appendLow anchor ends low
  have noRepeat := Q81NoLowCycle.injectiveOfRootLowPath
    (Q81NoLowCycle.noLowPredOfMul3 root) merged
  intro i hi j hj eq
  have same : orbit v (2+i)=orbit v (2+j) := by rw [orbit_add,orbit_add,ends]; exact eq
  have equal := noRepeat (2+i) (by omega) (2+j) (by omega) same
  omega

/-- The successor of a real return by valuation three is either weak
in the protected interval or already paid from a quarter source. -/
theorem after_three {N Z Q j S B : Nat} (large : 32≤N) (base : 4*N≤Z) (cap : Z<6*N)
    (phase : Z%3=2) (origin : Segment N Z j S B) (three : Segment Z Q 1 3 1) :
    PaidMeeting N ∨ ∃ b, 1≤b ∧ b≤2 ∧ step Q<4*N ∧
      Segment Q (step Q) 1 b 1 ∧ Segment N (step Q) (j+2) (S+3+b) (9*B+11*2^S) := by
  obtain ⟨history,_,_,capQ,_⟩ := three_reentry large base cap phase origin three
  have bits := point three
  obtain ⟨b,live,last⟩ := physical_next Q bits.1 bits.2
  by_cases strong : 3≤b
  · exact Or.inl (pay_quarter history last strong (by omega))
  have top := upperAt last (show 1≤b by omega)
  change 2*step Q≤3*Q+1 at top
  have whole : Segment N (step Q) (j+2) (S+3+b) (9*B+11*2^S) := by
    have raw := compose history last
    simp only [Nat.pow_one,Nat.mul_one,Nat.pow_add 2 S 3] at raw
    have cost : 3*(3*B+2^S)+2^S*8=9*B+11*2^S := by omega
    rw [cost] at raw
    exact raw
  exact Or.inr ⟨b,live,by omega,by omega,last,whole⟩

/-- At a small historical start the length of the ones run is irrelevant.
Its first real rupture pays whenever it is strong. -/
theorem small_start_ones {N V j S B : Nat} (history : Segment N V j S B)
    (live : 0<V) (odd : V%2=1) (price : V<2*N+1)
    (starts : FixedSourceRun.Ones V 1) :
    PaidMeeting N ∨ ∃ r, 1≤r ∧ FixedSourceRun.Ones V r ∧
      Segment (orbit V r) (orbit V (r+1)) 1 2 1 ∧
      Segment N (orbit V (r+1)) (j+(r+1)) (S+(r+2))
        (3^(r+1)*B+2^S*(3*(3^r-2^r)+2^r)) := by
  obtain ⟨r,a,run,liveA,factor⟩ := A2HalfAdaptive.first_break V odd
  cases r with
  | zero =>
    have first := starts 0 (by decide)
    change 3*V+1=2*orbit V 1 at first
    change 3*V+1=2^a*orbit V 1 at factor
    have size := Nat.mul_le_mul_right (orbit V 1)
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤a from liveA))
    change 4*orbit V 1≤2^a*orbit V 1 at size
    rw [←factor,first] at size
    have pos := orbit_pos V live 1
    omega
  | succ r =>
    let K := orbit V (r+1)
    let Q := orbit V (r+2)
    have last : Segment K Q 1 a 1 :=
      P5R3S5.step_segment K a (orbit_pos _ live _) (orbit_odd _ odd _) (by omega) factor
    by_cases strong : 3≤a
    · exact Or.inl (paid_after_ones history live odd price run strong last)
    have two : a=2 := by omega
    rw [two] at last
    have tail := compose (A2HalfAdaptive.ones_segment V (r+1) live odd run) last
    exact Or.inr ⟨r+1,by omega,run,last,by
      simpa only [Nat.pow_one,Nat.mul_one] using compose history tail⟩

/-- A phase-one starting point for the third valuation has a shadow
predecessor divisible by three, one low edge from its actual terminal. -/
theorem three_phase_one_root {Z Q : Nat} (live : 8<Z) (phase : Z%3=1)
    (edge : Segment Z Q 1 3 1) :
    ∃ v, v%3=0 ∧ Segment v Q 1 1 1 ∧ LowPath v 1 := by
  let v := (Z-1)/4
  have book : 8*Q=3*Z+1 := edge.book
  have bits := point edge
  have eq : 2*Q=3*v+1 := by dsimp only [v]; omega
  have vPos : 0<v := by dsimp only [v]; omega
  have vOdd : v%2=1 := by dsimp only [v]; omega
  have first : Segment v Q 1 1 1 := compile_word [1] vPos vOdd bits.1 bits.2 (by simp [ValWord]) eq
  have ends : orbit v 1=Q := A2Header.physical_endpoint first.physical
  refine ⟨v,by dsimp only [v]; omega,first,?_⟩
  intro i hi
  have zero : i=0 := by omega
  subst i
  change Q81NoLowCycle.LowEdge v (orbit v 1)
  rw [ends]
  exact Or.inl eq

end CollatzCharacterBridge.Q81HighConsumers
