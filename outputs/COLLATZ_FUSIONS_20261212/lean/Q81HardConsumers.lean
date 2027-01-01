import Q81SharpActivation
import B8ExactBalance

namespace CollatzCharacterBridge.Q81HardConsumers

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (B67 X pivotHistory)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (Descended PaidMeeting)
open Front4bB8Weak (Outcome consumeUnderThree)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

private theorem terminalBits {x q a : Nat} (edge : Segment x q 1 a 1) :
    0<q ∧ q%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem edgeBound {p q a s : Nat} (edge : Segment p q 1 a 1) (exponent : s≤a) :
    2^s*q≤3*p+1 :=
  edge.book ▸ Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) exponent)

/-- The hard block returns to B8 in a tight window and preserves both the
four-return connector and the ledger from the same N. -/
theorem hard_terminal {N U V Z Q j S B : Nat} (large : 32≤N)
    (origin : Segment N U j S B) (dose : Segment U V 1 2 1)
    (ones : Segment V Z 2 2 5) (last : Segment Z Q 1 3 1)
    (above : 2*N+1≤V) (height : Z<6*N) :
    27*N<16*Q ∧ 4*Q<9*N ∧ Front4bB8Debt.Admitted N Q ∧
      Segment U Q 4 7 103 ∧ Segment N Q (j+4) (S+7) (81*B+2^S*103) := by
  have terminal : Segment V Q 3 5 19 := compose ones last
  have eq : 32*Q=27*V+19 := terminal.book
  have edge : 8*Q=3*Z+1 := last.book
  have low : 27*N<16*Q := by omega
  have high : 4*Q<9*N := by omega
  have localBook : Segment U Q 4 7 103 := compose dose terminal
  exact ⟨low,high,⟨by omega,by omega,(terminalBits last).2,by omega⟩,
    localBook,compose origin localBook⟩

/-- The synchronized half-source has a real independent three-return book.
Its price in the outstanding hard case is at least N, and divisibility by 3
precludes prepending another positive physical edge. -/
theorem half_source {N U V Z Q : Nat}
    (dose : Segment U V 1 2 1) (ones : Segment V Z 2 2 5)
    (last : Segment Z Q 1 3 1) (above : 2*N+1≤V) (height : 3*V<8*N) :
    let w := (V-1)/2
    N≤w ∧ 3*w<4*N ∧ w%2=1 ∧ w%3=0 ∧ Segment w Q 3 4 23 := by
  let w := (V-1)/2
  have first : 4*V=3*U+1 := dose.book
  have run : 4*Z=9*V+5 := ones.book
  have term : Segment V Q 3 5 19 := compose ones last
  have eq : 32*Q=27*V+19 := term.book
  have sourceEq : 16*Q=27*w+23 := by dsimp only [w]; omega
  have pos : 0<w := by dsimp only [w]; omega
  have odd : w%2=1 := by dsimp only [w]; omega
  obtain ⟨qp,qo⟩ := terminalBits last
  exact ⟨by omega,by omega,odd,by omega,
    compile_word [1,2,1] pos odd qp qo (by simp [ValWord]) sourceEq⟩

theorem no_edge_to_half {p w a : Nat} (phase : w%3=0) :
    ¬ Segment p w 1 a 1 := by
  intro edge
  have book : 2^a*w=3*p+1 := edge.book
  have bad : (2^a*w)%3=0 := by
    rw [Nat.mul_mod,phase,Nat.mul_zero]
  omega

/-- A strong edge directly after the hard return descends under N. -/
theorem strong_next {N Q R j S B a : Nat} (large : 32≤N)
    (history : Segment N Q j S B) (height : 4*Q<9*N)
    (edge : Segment Q R 1 a 1) (strong : 3≤a) :
    Segment N R (j+1) (S+a) (3*B+2^S) ∧ Descended N := by
  have bound : 8*R≤3*Q+1 := edgeBound edge strong
  have composed : Segment N R (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose history edge
  have bits := terminalBits edge
  exact ⟨composed,⟨R,_,_,_,bits.1,bits.2,by omega,composed⟩⟩

/-- Even after an intervening physical return, a strong next edge is
covered by the quarter source, with its own clock and cost. -/
theorem strong_after_weak {N Q R T j S B a b : Nat} (large : 32≤N)
    (history : Segment N Q j S B) (height : 4*Q<9*N)
    (first : Segment Q R 1 a 1) (last : Segment R T 1 b 1)
    (live : 1≤a) (strong : 3≤b) :
    Segment N T (j+1+1) (S+a+b) (3*(3*B+2^S)+2^(S+a)) ∧
      PaidMeeting N := by
  have bound : 2*R≤3*Q+1 := edgeBound first live
  have beforeLast : Segment N R (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose history first
  have ends : step R=T := A2Header.physical_endpoint last.physical
  have factor : 3*R+1=2^b*step R := by rw [ends]; exact last.book.symm
  have price : R<4*N+1 := by omega
  obtain ⟨p,o,c,main,aux,_⟩ := A2SecondOne.quarter_capture beforeLast price strong factor
  rw [ends] at main aux
  have bits := terminalBits last
  exact ⟨main,⟨_,T,_,_,_,_,_,_,p,o,c,bits.1,bits.2,main,aux⟩⟩

/-- After two more doses, comparison with the original incumbent K
is exactly the affine margin in V, not a heuristic on the latest pivot. -/
theorem two_twos {N K V Z Q R T j S B : Nat} (large : 32≤N) (cap : K<3*N)
    (history : Segment N V j S B) (ones : Segment V Z 2 2 5)
    (last : Segment Z Q 1 3 1) (first : Segment Q R 1 2 1)
    (second : Segment R T 1 2 1) :
    Segment V T 5 9 395 ∧ Segment N T (j+5) (S+9) (243*B+2^S*395) ∧
      (T<K ↔ 243*V+395<512*K) ∧ (243*V+395<512*K → Outcome N K) := by
  have tail : Segment V T 5 9 395 := compose (compose ones last) (compose first second)
  have book : 512*T=243*V+395 := tail.book
  have eq : T<K ↔ 243*V+395<512*K := by omega
  have composed := compose history tail
  refine ⟨tail,composed,eq,?_⟩
  intro margin
  have below := eq.mpr margin
  have bits := terminalBits second
  exact consumeUnderThree large below (by omega) bits.1 bits.2 composed

/-- A simple sufficient V-window for the preceding exact Q81 margin. -/
theorem exact_margin_of_five_bound (t V : Nat) (width : 5*V≤12*seed t) :
    243*V+395<512*X t := by
  have book := (pivotHistory t).2.2.2.2.book
  simp only [Nat.reducePow] at book
  have large := (pivotHistory t).1
  omega

end CollatzCharacterBridge.Q81HardConsumers
