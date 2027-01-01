import Q81OverflowStrong

namespace CollatzCharacterBridge.Q81PaidThirdStart

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (PaidMeeting Descended)
open Front4bB8Debt (Admitted)
open FixedSourceRun (Ones)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def source (V : Nat) : Nat := (V-2)/3

/-- Prepending one physical return to the half-source path extends its
affordable starting window to V<3N+2 in phase two modulo three. -/
theorem priced_run {N V j S B r a : Nat} (origin : Segment N V j S B)
    (live : 4<V) (odd : V%2=1) (phase : V%3=2) (price : V<3*N+2)
    (run : Ones V (r+1)) (strong : 3≤a)
    (last : Segment (orbit V (r+1)) (orbit V (r+2)) 1 a 1) :
    0<source V ∧ source V%2=1 ∧ source V<N ∧
    Segment N (orbit V (r+2)) (j+(r+2)) (S+(r+1+a))
      (3^(r+2)*B+2^S*A2HalfAdaptive.originalCost r) ∧
    Segment (source V) (orbit V (r+2)) (r+3) (1+(r+a))
      (3^(r+2)+2*A2HalfAdaptive.sourceCost r) ∧ PaidMeeting N := by
  -- The local transport constructs the half-source segment. Its
  -- arithmetic bound V is used only for that construction; the actual
  -- price below the original N is proved for source V below.
  obtain ⟨hp,ho,_,original,aux⟩ :=
    A2HalfAdaptive.local_capture V V r a (by omega) odd (by omega) run strong last.book.symm
  have sp : 0<source V := by unfold source; omega
  have so : source V%2=1 := by unfold source; omega
  have below : source V<N := by unfold source; omega
  have leadBook : 2*A2HalfAdaptive.half V=3*source V+1 := by
    unfold A2HalfAdaptive.half source
    omega
  have lead : Segment (source V) (A2HalfAdaptive.half V) 1 1 1 :=
    compile_word [1] sp so hp ho (by simp [ValWord]) leadBook
  have sourcePath : Segment (source V) (orbit V (r+2)) (r+3) (1+(r+a))
      (3^(r+2)+2*A2HalfAdaptive.sourceCost r) := by
    have chain := compose lead aux
    rw [show 1+(r+2)=r+3 by omega] at chain
    simpa only [Nat.pow_one,Nat.mul_one] using chain
  have whole := compose origin original
  exact ⟨sp,so,below,whole,sourcePath,
    ⟨_,_,_,_,_,_,_,_,sp,so,below,orbit_pos _ (by omega) _,orbit_odd _ odd _,whole,sourcePath⟩⟩

/-- A weak first break is recorded on the original orbit, with the
entire affine bill from V and from N. -/
def WeakBreak (N V j S B : Nat) : Prop :=
  ∃ r, Ones V r ∧ Segment (orbit V r) (orbit V (r+1)) 1 2 1 ∧
    Segment V (orbit V (r+1)) (r+1) (r+2) (3*(3^r-2^r)+2^r) ∧
    Segment N (orbit V (r+1)) (j+(r+1)) (S+(r+2))
      (3^(r+1)*B+2^S*(3*(3^r-2^r)+2^r))

theorem first_break {N V j S B : Nat} (big : 32≤N) (origin : Segment N V j S B)
    (live : 4<V) (odd : V%2=1) (phase : V%3=2) (price : V<3*N+2) :
    PaidMeeting N ∨ WeakBreak N V j S B := by
  obtain ⟨r,a,run,lower,factor⟩ := A2HalfAdaptive.first_break V odd
  let L := orbit V r
  let Q := orbit V (r+1)
  have last : Segment L Q 1 a 1 :=
    P5R3S5.step_segment L a (orbit_pos _ (by omega : 0<V) _) (orbit_odd _ odd _) (by omega) factor
  by_cases two : a=2
  · rw [two] at last
    have part : Segment V L r r (3^r-2^r) :=
      A2HalfAdaptive.ones_segment V r (by omega) odd run
    have tail : Segment V Q (r+1) (r+2) (3*(3^r-2^r)+2^r) := by
      simpa only [Nat.pow_one,Nat.mul_one] using compose part last
    exact Or.inr ⟨r,run,last,tail,compose origin tail⟩
  have strong : 3≤a := by omega
  cases r with
  | zero =>
    change Segment V (step V) 1 a 1 at last
    exact Or.inl (Q81HighConsumers.pay_quarter origin last strong (by omega))
  | succ r =>
    exact Or.inl ((priced_run (r:=r) origin live odd phase price run strong last).2.2.2.2.2)

theorem from_overflow_three {N Z V j S B : Nat} (big : 32≤N)
    (price : Z<8*N+5) (phase : Z%3=2)
    (origin : Segment N Z j S B) (edge : Segment Z V 1 3 1) :
    PaidMeeting N ∨ WeakBreak N V (j+1) (S+3) (3*B+2^S) := by
  have book : 8*V=3*Z+1 := edge.book
  have odd : V%2=1 := by
    rw [←A2Header.physical_endpoint edge.physical]
    exact step_odd _
  have orig : Segment N V (j+1) (S+3) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin edge
  exact first_break big orig (by omega) odd (by omega) (by omega)

/-- A further high three after two ones strictly lowers the current
B8 rank, whenever the two ones begin at a B8 return of adequate size. -/
theorem two_ones_three_rank {N V Z Q j S B : Nat}
    (admit : Admitted N V) (origin : Segment N V j S B)
    (pre : Segment V Z 2 2 5) (last : Segment Z Q 1 3 1) :
    Segment V Q 3 5 19 ∧ Segment N Q (j+3) (S+5) (27*B+2^S*19) ∧
    (Descended N ∨ (Admitted N Q ∧ Q-N<V-N)) := by
  have tail : Segment V Q 3 5 19 := compose pre last
  have p : 0<Q ∧ Q%2=1 := by
    rw [←A2Header.physical_endpoint last.physical]
    exact ⟨step_pos _,step_odd _⟩
  have book : 32*Q=27*V+19 := tail.book
  have smaller : Q<V := by omega
  have full := compose origin tail
  refine ⟨tail,full,?_⟩
  by_cases low : Q<N
  · exact Or.inl ⟨Q,_,_,_,p.1,p.2,low,full⟩
  have width := admit.2.1
  exact Or.inr ⟨⟨by omega,by omega,p.2,by omega⟩,Nat.sub_lt_sub_right (by omega) smaller⟩

end CollatzCharacterBridge.Q81PaidThirdStart
