import Mer444
open Mer444 TerrasClock

#print axioms Mer444.splitMass
#print axioms Mer444.kraft
#print axioms Mer444.lower
#print axioms Mer444.multiplicity
#check Mer444.kraft
#check Mer444.multiplicity

def p0 (y : Nat) := if y%3=2 then 1 else 3
def p1 (y : Nat) := if y%3=2 then 2 else 0
example : mass p0 p1 2 [2,8] = 3^2 := by decide
example : mass p0 p1 2 [2,8] ≤ 3^2 := by
  apply kraft (y:=2)
  · intro y; unfold p0 p1; split <;> decide
  · decide
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro z hz
    rcases hz with rfl|rfl <;> decide
example : mass p0 p1 1 [1,4] = 3 := by decide
example : mass p0 p1 1 [1,1,4] > 3 := by decide
example : mass (fun _ => 0) (fun _ => 0) 0 [0] = 1 := by decide
example : mass (fun _ => 0) (fun _ => 0) 1 [0] = 0 := by decide
