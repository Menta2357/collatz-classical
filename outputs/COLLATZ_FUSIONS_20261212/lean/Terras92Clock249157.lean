import TerrasUniform91

namespace Terras92Clock249157

open TerrasClock
open Terras88 (verifiedHeight valleyTimes)
open Terras90Q0Price (chronologicalHeights product shiftedProduct)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

/-- The first explicit 92-run boundary clock supplied by the UV121 adapter. -/
def boundaryClock : Nat × Nat := (249, 157)

/-- A deliberately coarse envelope: every one of the 92 physical run starts
is charged only at the already verified finite-range boundary. -/
def floors : List Nat := List.replicate 92 verifiedHeight

theorem floorsLength : floors.length = 92 := by decide

/-- Exact integer comparison for the single predeclared clock. -/
theorem strictEnvelope :
    3 ^ boundaryClock.2 * shiftedProduct floors <
      2 ^ boundaryClock.1 * product floors := by
  decide

private theorem productPositive (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) :
    0 < product xs := by
  induction xs with
  | nil => decide
  | cons x tail ih =>
      exact Nat.mul_pos (positive x List.mem_cons_self)
        (ih (fun y hy => positive y (List.mem_cons_of_mem _ hy)))

/-- If the endpoint did not descend, the undiscounted physical product would
contradict the exact 92-factor envelope.  Equality and positive displacement
are excluded together. -/
theorem noNondecrease {N k : Nat} (large : verifiedHeight < N)
    (first : FirstContraction N k) (runs : oddRuns N k = 92)
    (clock : (k, oddCount N k) = boundaryClock) : ¬ N ≤ orbit N k := by
  intro nondecrease
  let xs := chronologicalHeights N k
  have len : xs.length = 92 := by
    simp only [xs, chronologicalHeights, List.length_map, Terras88.valleyTimes_length, runs]
  have lower : ∀ x ∈ xs, verifiedHeight ≤ x := by
    intro x hx
    exact Nat.le_trans (Nat.le_of_lt large)
      (Terras90Q0Price.chronological_lower first x hx)
  have posN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) large
  have budget : 2 ^ k * product xs ≤
      3 ^ (oddCount N k) * shiftedProduct xs := by
    have physical := TerrasDisplacement.physicalCrossingProduct first
    have scaled : N * (2 ^ k * product xs) ≤
        N * (3 ^ (oddCount N k) * shiftedProduct xs) := by
      calc
        _ = 2 ^ k * N * product xs := by ac_rfl
        _ ≤ 2 ^ k * orbit N k * product xs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nondecrease)
        _ ≤ 3 ^ (oddCount N k) * N * shiftedProduct xs := physical
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_left scaled posN
  have shape : xs.length = floors.length := by rw [len, floorsLength]
  have above : ∀ pair ∈ xs.zip floors, pair.2 ≤ pair.1 := by
    intro pair mem
    obtain ⟨i, hi, item⟩ := List.mem_iff_getElem.mp mem
    have bounds : i < xs.length ∧ i < floors.length := by
      simpa only [List.length_zip, Nat.lt_min] using hi
    rw [List.getElem_zip] at item
    rw [← item]
    rw [show floors[i]'bounds.2 = verifiedHeight by
      unfold floors
      rw [List.getElem_replicate]]
    exact lower _ (List.getElem_mem bounds.1)
  have positive : 0 < product xs :=
    productPositive xs (fun x hx => Nat.lt_of_lt_of_le (by decide : 0 < verifiedHeight) (lower x hx))
  have strict : 3 ^ (oddCount N k) * shiftedProduct floors <
      2 ^ k * product floors := by
    have clockK : k = boundaryClock.1 := congrArg Prod.fst clock
    have clockD : oddCount N k = boundaryClock.2 := congrArg Prod.snd clock
    rw [clockD, clockK]
    exact strictEnvelope
  exact TerrasDisplacement.excludeFromEnvelope shape above positive budget strict

/-- Scoped 92-run extension at one exact clock.  It reuses the same recorded
finite-range premise as `TerrasUniform91`; no new Weaver or cycle premise is
introduced.  Existence of this first coefficient crossing remains an input. -/
theorem firstDescentAtBoundaryClock {N k : Nat} (input : TerrasUniform91.Inputs)
    (seed : 2 ≤ N) (first : FirstContraction N k) (runs : oddRuns N k = 92)
    (clock : (k, oddCount N k) = boundaryClock) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ (oddCount N k) * N + additive N k := by
  refine ⟨?_, fun _ h => prior_no_descent first h, exact_book N k⟩
  by_cases small : N ≤ verifiedHeight
  · exact input.base.finiteRange N k seed small first
  · exact Nat.lt_of_not_ge (noNondecrease (Nat.lt_of_not_ge small) first runs clock)

end Terras92Clock249157

#print axioms Terras92Clock249157.strictEnvelope
#print axioms Terras92Clock249157.noNondecrease
#print axioms Terras92Clock249157.firstDescentAtBoundaryClock
