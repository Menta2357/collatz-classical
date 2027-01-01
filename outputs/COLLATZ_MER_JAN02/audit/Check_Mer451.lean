import Mer451
open Mer449 Mer422
#print axioms Mer451.headTrace
#print axioms Mer451.transport
#print axioms Mer451.mono
#print axioms Mer451.compare
#print axioms Mer451.originals
#print axioms Mer451.countBound
#check Mer451.transport
#check Mer451.countBound
def test (w : Mer447.Word) : Nat := if w = [true,false,true] then 1 else 0
example : total 8 (fun u => test (trace (5+3*u) 3)) = 1 := by decide
example : total 8 (fun u => test (trace (2+2*u) 3)) = 0 := by decide
example : Mer447.total 3 test = 1 := by decide
example : total 1 (fun u => (trace (7+5*u) 0).length+1) = 1 := by decide
