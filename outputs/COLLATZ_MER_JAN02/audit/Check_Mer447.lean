import Mer447
open Mer447
#print axioms Mer447.size
#print axioms Mer447.member
#print axioms Mer447.unique
#print axioms Mer447.branch
#print axioms Mer447.splitWord
#print axioms Mer447.constTotal
#print axioms Mer447.core
#print axioms Mer447.factor
#print axioms Mer447.phase48
#print axioms Mer447.concentration48
#check Mer447.phase48
#check Mer447.concentration48
def sample (w : Word) : Nat := if w.head? = some true then 61 else 59
example : countPhase sample 2 2 0 61 5 = 8 := by decide
example : countPhase sample 2 2 1 61 5 = 8 := by decide
example : countPhase sample 2 0 1 61 3 = 8 := by decide
example : countPhase sample 2 2 1 60 5 = 24 := by decide
