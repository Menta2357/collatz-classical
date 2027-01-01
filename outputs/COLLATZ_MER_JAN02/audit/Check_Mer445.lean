import Mer445
open Mer445 TerrasClock
#print axioms Mer445.route
#print axioms Mer445.scale
#print axioms Mer445.scaledMass
#print axioms Mer445.localBound
#print axioms Mer445.globalPrice
#print axioms Mer445.multiplicity
#check Mer445.multiplicity
example : [1,4].length ≤ 2^1 := by
  apply Mer445.multiplicity (B:=2) (K:=256) (p0:=fun _ => 1) (p1:=fun _ => 1)
    (c0:=fun _ => 256) (c1:=fun _ => 256) (n:=1) (y:=2)
  · decide
  · decide
  · intro; exact Nat.le_refl 2
  · intro; simp
  · intro; simp
  · decide
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro z hz
    rcases hz with rfl|rfl <;> decide
  · intro z _
    simp [cost]
example : Priced 1 1 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 4 1 := by
  intro t ht
  have : t=0 := by omega
  subst t
  decide
example : cost (fun y => y) (fun y => 3*y) 2 2 = 7 := by decide
example : cost (fun _ => 9) (fun _ => 9) 4 0 = 0 := by decide
