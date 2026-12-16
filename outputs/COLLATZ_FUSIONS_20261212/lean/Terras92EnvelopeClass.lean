import TerrasUniform91

namespace Terras92EnvelopeClass

open TerrasClock
open Terras88 (verifiedHeight)
open Terras90Q0Price (chronologicalHeights product shiftedProduct)

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 512

/-- The coarse 92-factor payment.  It depends only on the proposed clock
`(k,d)` and the already verified finite-range height. -/
def EnvelopePaid (k d : Nat) : Prop :=
  3 ^ d * (verifiedHeight + 1) ^ 92 <
    2 ^ k * verifiedHeight ^ 92

/-- The uniform floor list used by the parametric envelope. -/
def floors : List Nat := List.replicate 92 verifiedHeight

theorem floorsLength : floors.length = 92 := by decide

theorem productFloors : product floors = verifiedHeight ^ 92 := by decide

theorem shiftedProductFloors :
    shiftedProduct floors = (verifiedHeight + 1) ^ 92 := by decide

theorem strictEnvelopeOfPaid {k d : Nat} (paid : EnvelopePaid k d) :
    3 ^ d * shiftedProduct floors < 2 ^ k * product floors := by
  simpa only [shiftedProductFloors, productFloors] using paid

private theorem productPositive (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) :
    0 < product xs := by
  induction xs with
  | nil => decide
  | cons x tail ih =>
      exact Nat.mul_pos (positive x List.mem_cons_self)
        (ih (fun y hy => positive y (List.mem_cons_of_mem _ hy)))

/-- Every physically admitted first coefficient crossing with 92 odd runs
that pays the coarse envelope must genuinely descend.  The theorem does not
assert that such a crossing exists. -/
theorem noNondecreaseOfEnvelope {N k d : Nat} (large : verifiedHeight < N)
    (first : FirstContraction N k) (runs : oddRuns N k = 92)
    (odds : oddCount N k = d) (paid : EnvelopePaid k d) :
    ¬ N ≤ orbit N k := by
  intro nondecrease
  let xs := chronologicalHeights N k
  have len : xs.length = 92 := by
    simp only [xs, chronologicalHeights, List.length_map,
      Terras88.valleyTimes_length, runs]
  have lower : ∀ x ∈ xs, verifiedHeight ≤ x := by
    intro x hx
    exact Nat.le_trans (Nat.le_of_lt large)
      (Terras90Q0Price.chronological_lower first x hx)
  have posN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) large
  have budget : 2 ^ k * product xs ≤ 3 ^ d * shiftedProduct xs := by
    have physical := TerrasDisplacement.physicalCrossingProduct first
    have scaled : N * (2 ^ k * product xs) ≤
        N * (3 ^ (oddCount N k) * shiftedProduct xs) := by
      calc
        _ = 2 ^ k * N * product xs := by ac_rfl
        _ ≤ 2 ^ k * orbit N k * product xs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ nondecrease)
        _ ≤ 3 ^ (oddCount N k) * N * shiftedProduct xs := physical
        _ = _ := by ac_rfl
    rw [odds] at scaled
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
    productPositive xs (fun x hx =>
      Nat.lt_of_lt_of_le (by decide : 0 < verifiedHeight) (lower x hx))
  exact TerrasDisplacement.excludeFromEnvelope shape above positive budget
    (strictEnvelopeOfPaid paid)

/-- Parametric bulk theorem for the 92-run frontier.  The finite-range branch
consumes exactly the recorded `Inputs` premise; the large branch consumes only
physical admission and the coarse envelope. -/
theorem firstDescentAtPaidClock {N k d : Nat} (input : TerrasUniform91.Inputs)
    (seed : 2 ≤ N) (first : FirstContraction N k)
    (runs : oddRuns N k = 92) (odds : oddCount N k = d)
    (paid : EnvelopePaid k d) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ (oddCount N k) * N + additive N k := by
  refine ⟨?_, fun _ h => prior_no_descent first h, exact_book N k⟩
  by_cases small : N ≤ verifiedHeight
  · exact input.base.finiteRange N k seed small first
  · exact Nat.lt_of_not_ge
      (noNondecreaseOfEnvelope (Nat.lt_of_not_ge small) first runs odds paid)

/-- Exact new clock payment, distinct from `(249,157)`. -/
theorem paid251158 : EnvelopePaid 251 158 := by
  unfold EnvelopePaid
  decide

/-- Conditional theorem for the next natural odd-count candidate.  Physical
admission remains explicit in the hypotheses. -/
theorem firstDescentAt251158 {N : Nat} (input : TerrasUniform91.Inputs)
    (seed : 2 ≤ N) (first : FirstContraction N 251)
    (runs : oddRuns N 251 = 92) (odds : oddCount N 251 = 158) :
    orbit N 251 < N ∧ (∀ j < 251, N ≤ orbit N j) ∧
      2 ^ 251 * orbit N 251 = 3 ^ (oddCount N 251) * N + additive N 251 :=
  firstDescentAtPaidClock input seed first runs odds paid251158

/-- One exact source realizing the new physical clock. -/
def witness251158 : Nat :=
  2917977197351959631651777880825958017777753825312587685792772645426892266491

def witnessEndpoint : Nat :=
  1957542626443593415469414326745178949409415033903372058978637225340399799475

theorem witnessOddCount : oddCount witness251158 251 = 158 := by decide

theorem witnessOddRuns : oddRuns witness251158 251 = 92 := by decide

theorem witnessEndpointExact : orbit witness251158 251 = witnessEndpoint := by decide

end Terras92EnvelopeClass

#print axioms Terras92EnvelopeClass.firstDescentAtPaidClock
#print axioms Terras92EnvelopeClass.firstDescentAt251158
#print axioms Terras92EnvelopeClass.witnessOddRuns
#print axioms Terras92EnvelopeClass.witnessEndpointExact
