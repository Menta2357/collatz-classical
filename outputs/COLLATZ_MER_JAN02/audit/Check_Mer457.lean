import Mer457
open Mer457 Mer449 Mer447
#print axioms Mer457.lastSum
#print axioms Mer457.prices
#print axioms Mer457.surcharge
#print axioms Mer457.joint
#check Mer457.joint
example : item [true,false] = (1,false) := by decide
example : item [false,true] = (2,true) := by decide
example : raw (fun _ => (0,false)) [true] = 1 := by decide
example : cost (Mer452.table (fun _ => (0,false))) [true] = 3072 := by decide
example : few 3 = 8 := by decide
