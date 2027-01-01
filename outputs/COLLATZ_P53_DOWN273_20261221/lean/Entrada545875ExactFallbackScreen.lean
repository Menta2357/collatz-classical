import Entrada545875Exact

namespace Entrada545875ExactFallbackScreen
open Entrada545875Exact (good)
set_option maxHeartbeats 150000000

def screen : List Nat := (List.range 27).filter fun m =>
  let a := 18373266658387+160489808068608*m
  let c := 1132873078783+9895604649984*m
  let e := 2013996584503+17592186044416*m
  good a (27*160489808068608) c (27*9895604649984) &&
    good a (27*160489808068608) e (27*17592186044416)

theorem admittedRows : screen = [0,2,3,5,6,8,9,11,12,14,15,17,18,21,23,24,26] := by
  decide +kernel

#eval screen
#print axioms admittedRows
end Entrada545875ExactFallbackScreen
