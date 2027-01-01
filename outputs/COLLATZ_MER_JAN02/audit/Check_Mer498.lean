import Mer498
#print Mer498.blocks
#print Mer498.time
#print Mer498.last
#check Mer498.lower
#check Mer498.upper
#check Mer498.physical
#check Mer498.clock
#print axioms Mer498.lower
#print axioms Mer498.upper
#print axioms Mer498.physical
#print axioms Mer498.margin_ge
#print axioms Mer498.clock
example : Mer498.blocks 0 64 1 = false ∧ Mer498.time 0 64 = 0 ∧ Mer498.last 0 64 = 64 := by decide
example : Mer498.margin 1 = 192 ∧ Mer498.margin 2 = 576 := by decide
example : 64≤3*Mer498.t3 64 64 := (Mer498.lower (by decide) (by decide)).2.1
example : 256≤5*Mer498.t3 64 128 := (Mer498.lower (M:=64) (t:=128) (by decide) (by decide)).2.2 (by decide)
example : Mer498.blocks 1 0 1 = false := by
  have z : Mer495.next (Mer498.margin 1) 0 = 0 := by simp [Mer495.next]
  simp [Mer498.blocks,Mer497.triple,Mer497.stage,z,Mer494.bad,Mer494.outside,TerrasClock.oddCount]
