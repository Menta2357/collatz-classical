import R370ReserveXVetoAP62
namespace SeedBlock
open Pruned370 R370ReserveXVeto62
set_option maxHeartbeats 0
set_option maxRecDepth 1048576
def baseX : Nat := 3*134207651250809339781+2
def q (t s o : Nat) := 2^min 22 (133-t+s)*3^min 14 (o+1)
def check (u : Nat) := (List.range 134).all fun t =>
  (List.range 134).all fun s =>
    let B := 3*seed u+2
    let D := q t s (oddCount B s)
    decide ((orbit baseX t * 2^s)%D ≠ (orbit B s * 2^s)%D)
theorem ok0 : check 0 = true := by decide +kernel
theorem ok1 : check 1 = true := by decide +kernel
theorem ok2 : check 2 = true := by decide +kernel
theorem ok3 : check 3 = true := by decide +kernel
theorem ok4 : check 4 = true := by decide +kernel
theorem ok5 : check 5 = true := by decide +kernel
theorem ok6 : check 6 = true := by decide +kernel
theorem ok7 : check 7 = true := by decide +kernel
theorem valid (u : Nat) (hu : u<8) : check u=true := by
  have H : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
end SeedBlock
