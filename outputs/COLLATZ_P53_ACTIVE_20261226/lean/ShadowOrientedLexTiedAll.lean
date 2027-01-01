import ShadowOrientedLexHighAllNonThree
namespace ShadowOrientedLexTiedAll
open ShadowOrientedRegionLexMinimum
set_option maxHeartbeats 1500000

theorem badShape :
    ShadowOrientedLexTiedResidual16V2.bad.all (fun r => decide (r%32=31 ∧ r%3≠2))=true := by decide +kernel

/-- Entire inverse family a=9j+6, no upper parameter or remaining
exception. The statement is about the refined auxiliary minimum. -/
theorem exclude (j : Nat) : ¬LMin (9*j+6) true := by
  by_cases H : j%1728∈ShadowOrientedLexTiedResidual16V2.bad
  · have B := List.all_eq_true.mp badShape (j%1728) H
    simp only [decide_eq_true_eq] at B
    have H32 : j%32=31 := by omega
    have H3 : j%3≠2 := by omega
    let w:=(j+1)/32
    have E : j=32*w-1 := by unfold w; omega
    have wp : 0<w := by unfold w; omega
    have W : w%3≠0 := by omega
    rw [E]
    exact ShadowOrientedLexHighAllNonThree.exclude W
  · exact ShadowOrientedLexTiedResidual16V2.exclude H

theorem excludeResidue {a : Nat} (guard : a%9=6) : ¬LMin a true := by
  have E : a=9*(a/9)+6 := by omega
  rw [E]
  exact exclude (a/9)

end ShadowOrientedLexTiedAll
