import Front4bB8Reentry233
import Front4bAfterExpansiveThree

namespace CollatzCharacterBridge.Front4bB8ThreeWindow

open StagedCylinder (Segment compose)
open Front4bB8Reentry233 (endpoint physical_suffix)
open Front4bB8Weak (Outcome consumeUnderThree)
open A2CertifiedLanding (Landing reduce_window_certified)
open Front4bAfterExpansiveThree (seedSix parameterSix terminalSix sixHistory)

private theorem widthFromBook {N Z Q : Nat} (height : Z<24*N)
    (book : 256*Q=27*Z+53) : Q<3*N := by
  apply Nat.lt_of_mul_lt_mul_left (a := 256)
  rw [book]
  simp only [← Nat.mul_assoc,Nat.reduceMul]
  omega

/-- Take the exact suffix to the existing B8 weak-window consumer, ranked
    against the physical pivot in the same original history. -/
theorem consume_after_233 {N P Z j S B k d C : Nat}
    (origin : Segment N P j S B) (connector : Segment P Z k d C)
    (large : 32≤N) (pivot : 8*N<P) (positive : 0<Z) (phase : Z%512=273)
    (height : Z<24*N) :
    Segment N (endpoint Z) (j+k+3) (S+d+8)
        (27*(3^k*B+2^S*C)+2^(S+d)*53) ∧
      endpoint Z<3*N ∧ endpoint Z<P ∧ Outcome N P := by
  obtain ⟨qPos,qOdd,_,tail⟩ := physical_suffix positive phase
  have book : 256*endpoint Z=27*Z+53 := tail.book
  have width := widthFromBook height book
  have small : endpoint Z<P := Nat.lt_trans
    (Nat.lt_of_lt_of_le width (Nat.mul_le_mul_right N (by decide : 3≤8))) pivot
  have full : Segment N (endpoint Z) (j+k+3) (S+d+8)
      (27*(3^k*B+2^S*C)+2^(S+d)*53) := compose (compose origin connector) tail
  exact ⟨full,width,small,consumeUnderThree large small width qPos qOdd full⟩

/-- The sealed valuation-six history already lands in the A2 window. -/
theorem consume_six_history (t : Nat) :
    Segment (seedSix t) (terminalSix t) 95 150 11631466315894908699939878140961282101169501203 ∧
      Landing (seedSix t) (terminalSix t) := by
  obtain ⟨seedEq,width,_,_,_,_,history⟩ := sixHistory t
  have large : 1<seedSix t := by
    rw [seedEq]
    exact (Front4bRuptureThree.cutBounds (parameterSix t)).1
  have seedOdd : seedSix t%2=1 := by
    rw [seedEq,Front4bRuptureThree.seed,Nat.add_mod,Nat.mul_mod]
    simp only [Nat.reducePow,Nat.reduceMul,Nat.reduceMod,Nat.zero_mul,Nat.add_zero]
  have atTerminal := A2Header.physical_endpoint history.physical
  have qPos : 0<terminalSix t := atTerminal ▸ orbit_pos _ (by omega) _
  have qOdd : terminalSix t%2=1 := atTerminal ▸ orbit_odd _ seedOdd _
  exact ⟨history,reduce_window_certified large history qPos qOdd width⟩

end CollatzCharacterBridge.Front4bB8ThreeWindow
