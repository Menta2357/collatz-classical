import Q81ProtectedActivation

namespace CollatzCharacterBridge.Q81HighThreeCapture

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (PaidMeeting)

private theorem bits {Z Q a : Nat} (edge : Segment Z Q 1 a 1) : 0<Q ∧ Q%2=1 := by
  have terminal := A2Header.physical_endpoint edge.physical
  exact ⟨terminal ▸ step_pos Z,terminal ▸ step_odd Z⟩

/-- A phase-two predecessor prepays the half connector with a physical one. -/
theorem phaseTwoPaid {N V Z Q j S B : Nat}
    (origin : Segment N V j S B) (lead : Segment V Z 2 2 5)
    (last : Segment Z Q 1 3 1) (phase : V%3=2) (height : V<3*N+2) :
    let w := (V-2)/3
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Q (j+3) (S+5) (27*B+2^S*19) ∧
      Segment w Q 4 5 73 ∧ PaidMeeting N := by
  let w := (V-2)/3
  have pair : 4*Z=9*V+5 := lead.book
  have tail : Segment V Q 3 5 19 := compose lead last
  have equation : 32*Q=27*V+19 := tail.book
  have sourceEq : 32*Q=81*w+73 := by dsimp only [w]; omega
  have wp : 0<w := by dsimp only [w]; omega
  have wo : w%2=1 := by dsimp only [w]; omega
  have price : w<N := by dsimp only [w]; omega
  obtain ⟨qp,qo⟩ := bits last
  have auxiliary : Segment w Q 4 5 73 :=
    compile_word [1,1,2,1] wp wo qp qo (by simp [ValWord]) sourceEq
  have original : Segment N Q (j+3) (S+5) (27*B+2^S*19) := compose origin tail
  exact ⟨wp,wo,price,original,auxiliary,⟨w,Q,_,_,_,_,_,_,wp,wo,price,qp,qo,original,auxiliary⟩⟩

/-- Two physical ones and a three meet the half source when its own
strict price is available at the start of the ones. -/
theorem two_ones_half {N V Z Q j S B : Nat}
    (origin : Segment N V j S B) (lead : Segment V Z 2 2 5)
    (last : Segment Z Q 1 3 1) (height : V<2*N+1) :
    let w := (V-1)/2
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Q (j+3) (S+5) (27*B+2^S*19) ∧
      Segment w Q 3 4 23 ∧ PaidMeeting N := by
  let w := (V-1)/2
  have pair : 4*Z=9*V+5 := lead.book
  have tail : Segment V Q 3 5 19 := compose lead last
  have equation : 32*Q=27*V+19 := tail.book
  have sourceEq : 16*Q=27*w+23 := by dsimp only [w]; omega
  have wp : 0<w := by dsimp only [w]; omega
  have wo : w%2=1 := by dsimp only [w]; omega
  have price : w<N := by dsimp only [w]; omega
  obtain ⟨qp,qo⟩ := bits last
  have auxiliary : Segment w Q 3 4 23 :=
    compile_word [1,2,1] wp wo qp qo (by simp [ValWord]) sourceEq
  have original : Segment N Q (j+3) (S+5) (27*B+2^S*19) := compose origin tail
  exact ⟨wp,wo,price,original,auxiliary,⟨w,Q,_,_,_,_,_,_,wp,wo,price,qp,qo,original,auxiliary⟩⟩

/-- Below 6N at the high edge, a preceding run of at least three ones
has a cheap enough last three-one starting point. -/
theorem three_ones {N V Z Q j S B : Nat}
    (origin : Segment N V j S B) (lead : Segment V Z 3 3 19)
    (last : Segment Z Q 1 3 1) (height : Z<6*N) :
    let w := (V-1)/2
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Q (j+4) (S+6) (81*B+2^S*65) ∧
      Segment w Q 4 5 73 ∧ PaidMeeting N := by
  let w := (V-1)/2
  have trio : 8*Z=27*V+19 := lead.book
  have tail : Segment V Q 4 6 65 := compose lead last
  have equation : 64*Q=81*V+65 := tail.book
  have sourceEq : 32*Q=81*w+73 := by dsimp only [w]; omega
  have wp : 0<w := by dsimp only [w]; omega
  have wo : w%2=1 := by dsimp only [w]; omega
  have price : w<N := by dsimp only [w]; omega
  obtain ⟨qp,qo⟩ := bits last
  have auxiliary : Segment w Q 4 5 73 :=
    compile_word [1,1,2,1] wp wo qp qo (by simp [ValWord]) sourceEq
  have original : Segment N Q (j+4) (S+6) (81*B+2^S*65) := compose origin tail
  exact ⟨wp,wo,price,original,auxiliary,⟨w,Q,_,_,_,_,_,_,wp,wo,price,qp,qo,original,auxiliary⟩⟩

end CollatzCharacterBridge.Q81HighThreeCapture
