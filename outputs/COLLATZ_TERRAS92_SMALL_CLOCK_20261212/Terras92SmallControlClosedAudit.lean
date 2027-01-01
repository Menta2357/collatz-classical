import Terras92SmallControlClosed

open TerrasClock

example {N k : Nat} (lower : 2 ≤ N) (first : FirstContraction N k)
    (runs : oddRuns N k = 92) (upper : oddCount N k ≤ 2300) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ oddCount N k * N + additive N k :=
  Terras92SmallControlClosed.firstDescentClosed lower first runs upper

#print axioms Terras92SmallControlClosed.allSmallCross
#print axioms Terras92SmallControlClosed.smallClockControl
#print axioms Terras92SmallControlClosed.firstDescentClosed
