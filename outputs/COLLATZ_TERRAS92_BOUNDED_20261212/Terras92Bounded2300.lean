import Terras92EnvelopeClass

namespace Terras92Bounded2300

open TerrasClock
open Terras88 (verifiedHeight)
open Terras90Q0Price (chronologicalHeights product shiftedProduct)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512

def smallHeight : Nat := 100000

/-- The unique coefficient-crossing clock after an even final step. -/
def clockOfOdds (d : Nat) : Nat := Nat.log2 (3 ^ d) + 1

def PaidAt (H d : Nat) : Prop :=
  3 ^ d * (H + 1) ^ 92 < 2 ^ clockOfOdds d * H ^ 92

instance (H d : Nat) : Decidable (PaidAt H d) := by
  unfold PaidAt
  infer_instance

structure SweepState where
  p : Nat
  q : Nat
  k : Nat

def initial : SweepState := ⟨3 ^ 156, 2 ^ 248, 248⟩

/-- Advance from `3^d` and its next dyadic ceiling to the data for `3^(d+1)`.
Only one of the dyadic multipliers two and four can be the next ceiling. -/
def step (s : SweepState) : SweepState :=
  let p' := 3 * s.p
  if p' < 2 * s.q then ⟨p', 2 * s.q, s.k + 1⟩
  else ⟨p', 4 * s.q, s.k + 2⟩

def PaidState (s : SweepState) : Prop :=
  s.p * (smallHeight + 1) ^ 92 < s.q * smallHeight ^ 92

instance (s : SweepState) : Decidable (PaidState s) := by
  unfold PaidState
  infer_instance

/-- Tail-recursive exact verifier.  It carries powers forward instead of
recomputing `3^d` and the dyadic ceiling at every row. -/
def check (s : SweepState) : Nat → Bool
  | 0 => true
  | n + 1 => decide (PaidState s) && check (step s) n

def advance (s : SweepState) : Nat → SweepState
  | 0 => s
  | n + 1 => advance (step s) n

def Good (s : SweepState) : Prop :=
  0 < s.p ∧ s.q = 2 ^ s.k ∧ s.p < s.q ∧ s.q ≤ 2 * s.p

theorem initialGood : Good initial := by
  unfold Good initial
  decide

theorem stepGood {s : SweepState} (good : Good s) : Good (step s) := by
  rcases good with ⟨positive, power, upper, lower⟩
  by_cases branch : 3 * s.p < 2 * s.q
  · simp only [step, branch, if_pos]
    refine ⟨Nat.mul_pos (by decide) positive, ?_, branch, ?_⟩
    · calc
        2 * s.q = 2 * 2 ^ s.k := by rw [power]
        _ = 2 ^ (s.k + 1) := by rw [Nat.pow_succ]; ac_rfl
    · change 2 * s.q ≤ 2 * (3 * s.p)
      omega
  · simp only [step, branch, if_neg]
    refine ⟨Nat.mul_pos (by decide) positive, ?_, ?_, ?_⟩
    · calc
        4 * s.q = 4 * 2 ^ s.k := by rw [power]
        _ = 2 ^ (s.k + 2) := by rw [Nat.pow_add]; norm_num; ac_rfl
    · change 3 * s.p < 4 * s.q
      omega
    · change 4 * s.q ≤ 2 * (3 * s.p)
      omega

theorem advanceGood (s : SweepState) (good : Good s) (i : Nat) :
    Good (advance s i) := by
  induction i generalizing s with
  | zero => simpa only [advance] using good
  | succ i ih =>
      simp only [advance]
      exact ih (step s) (stepGood good)

theorem advanceP (s : SweepState) (i : Nat) :
    (advance s i).p = 3 ^ i * s.p := by
  induction i generalizing s with
  | zero => simp [advance]
  | succ i ih =>
      simp only [advance]
      rw [ih]
      have pstep : (step s).p = 3 * s.p := by
        unfold step
        dsimp only
        by_cases branch : 3 * s.p < 2 * s.q
        · rw [if_pos branch]
        · rw [if_neg branch]
      rw [pstep, Nat.pow_succ]
      ac_rfl

theorem advanceInitialP (i : Nat) :
    (advance initial i).p = 3 ^ (156 + i) := by
  rw [advanceP]
  simp only [initial]
  rw [Nat.pow_add]
  ac_rfl

theorem exponentOfGood {s : SweepState} (good : Good s) :
    s.k = Nat.log2 s.p + 1 := by
  rcases good with ⟨positive, power, upper, lower⟩
  cases clock : s.k with
  | zero =>
      have one : s.q = 1 := by simpa [clock] using power
      omega
  | succ t =>
      have qeq : s.q = 2 ^ (t + 1) := by simpa [clock] using power
      have scaled : 2 ^ t * 2 ≤ s.p * 2 := by
        calc
          2 ^ t * 2 = 2 ^ (t + 1) := by rw [Nat.pow_succ]
          _ = s.q := qeq.symm
          _ ≤ 2 * s.p := lower
          _ = s.p * 2 := by ac_rfl
      have floor : 2 ^ t ≤ s.p :=
        Nat.le_of_mul_le_mul_right scaled (by decide : 0 < 2)
      have below : s.p < 2 ^ (t + 1) := upper.trans_le (Nat.le_of_eq qeq)
      have nonzero : s.p ≠ 0 := Nat.ne_of_gt positive
      have left : t ≤ Nat.log2 s.p := (Nat.le_log2 nonzero).2 floor
      have right : Nat.log2 s.p < t + 1 := (Nat.log2_lt nonzero).2 below
      omega

theorem checkAt {s : SweepState} {n i : Nat} (checked : check s n = true)
    (inside : i < n) : PaidState (advance s i) := by
  induction i generalizing s n with
  | zero =>
      cases n with
      | zero => omega
      | succ n =>
          have both : decide (PaidState s) = true ∧ check (step s) n = true := by
            simpa only [check, Bool.and_eq_true] using checked
          simpa only [advance] using (of_decide_eq_true both.1)
  | succ i ih =>
      cases n with
      | zero => omega
      | succ n =>
          have both : decide (PaidState s) = true ∧ check (step s) n = true := by
            simpa only [check, Bool.and_eq_true] using checked
          have prior : i < n := by omega
          simpa only [advance] using ih both.2 prior

/-- The single predeclared finite certificate: 2,145 exact inequalities. -/
theorem checkCertificate : check initial 2145 = true := by decide

theorem paid100k {d : Nat} (lower : 156 ≤ d) (upper : d ≤ 2300) :
    PaidAt smallHeight d := by
  let i := d - 156
  have inside : i < 2145 := by dsimp only [i]; omega
  have paid := checkAt checkCertificate inside
  have pvalue : (advance initial i).p = 3 ^ d := by
    rw [advanceInitialP]
    congr 1
    dsimp only [i]
    omega
  have good := advanceGood initial initialGood i
  have kval := exponentOfGood good
  have qvalue : (advance initial i).q = 2 ^ clockOfOdds d := by
    calc
      _ = 2 ^ (advance initial i).k := good.2.1
      _ = 2 ^ (Nat.log2 (advance initial i).p + 1) := by rw [kval]
      _ = 2 ^ clockOfOdds d := by rw [pvalue]; rfl
  unfold PaidState at paid
  unfold PaidAt
  simpa only [pvalue, qvalue] using paid

/-- A first coefficient crossing whose final source is even has the unique
dyadic clock immediately above `3^d`. -/
theorem clockOfFirst {N k d : Nat} (first : FirstContraction N k)
    (odds : oddCount N k = d) : k = clockOfOdds d := by
  cases k with
  | zero =>
      have positive := first_contraction_pos first
      omega
  | succ t =>
      have lastEven := first_contraction_last_even first
      have notOdd : ¬ orbit N t % 2 = 1 := by omega
      have countSame : oddCount N (t + 1) = oddCount N t := by
        simp [oddCount, notOdd]
      have floor : 2 ^ t ≤ 3 ^ d := by
        calc
          _ ≤ 3 ^ (oddCount N t) := first.2 t (Nat.lt_succ_self t)
          _ = 3 ^ d := by rw [← countSame, odds]
      have ceiling : 3 ^ d < 2 ^ (t + 1) := by simpa only [odds] using first.1
      have nonzero : 3 ^ d ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
      have left : t ≤ Nat.log2 (3 ^ d) := (Nat.le_log2 nonzero).2 floor
      have right : Nat.log2 (3 ^ d) < t + 1 := (Nat.log2_lt nonzero).2 ceiling
      unfold clockOfOdds
      omega

/-- Number of even source states among shortcut indices `0,...,k-1`. -/
def evenCount (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => evenCount N k + if orbit N k % 2 = 0 then 1 else 0

theorem oddEvenCount (N k : Nat) : oddCount N k + evenCount N k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases Nat.mod_two_eq_zero_or_one (orbit N k) with even | odd
      · have notOdd : ¬ orbit N k % 2 = 1 := by omega
        simp [oddCount, evenCount, notOdd, even, ih]
        omega
      · have notEven : ¬ orbit N k % 2 = 0 := by omega
        simp [oddCount, evenCount, odd, notEven, ih]
        omega

/-- Every odd run is paired with an even step, except possibly the run still
open at the end of the prefix. -/
theorem runEvenBounds (N k : Nat) :
    oddRuns N k ≤ evenCount N k + 1 ∧
      (orbit N (k - 1) % 2 = 0 → oddRuns N k ≤ evenCount N k) := by
  induction k with
  | zero => simp [oddRuns, evenCount]
  | succ k ih =>
      rcases Nat.mod_two_eq_zero_or_one (orbit N k) with even | odd
      · have notOdd : ¬ orbit N k % 2 = 1 := by omega
        have runsSame : oddRuns N (k + 1) = oddRuns N k := by
          rw [oddRuns_succ]
          simp only [notOdd, false_and, if_false, Nat.add_zero]
        have evensSucc : evenCount N (k + 1) = evenCount N k + 1 := by
          simp only [evenCount, even, if_pos]
        constructor
        · rw [runsSame, evensSucc]
          omega
        · intro _
          rw [runsSame, evensSucc]
          exact ih.1
      · have notEven : ¬ orbit N k % 2 = 0 := by omega
        have evensSame : evenCount N (k + 1) = evenCount N k := by
          simp [evenCount, odd, notEven]
        constructor
        · rw [oddRuns_succ, evensSame]
          simp only [odd, true_and]
          by_cases start : k = 0 ∨ orbit N (k - 1) % 2 = 0
          · rw [if_pos start]
            by_cases zero : k = 0
            · subst k
              simp [oddRuns, evenCount]
            · have previousEven : orbit N (k - 1) % 2 = 0 :=
                start.resolve_left zero
              have prior := ih.2 previousEven
              omega
          · rw [if_neg start]
            exact ih.1
        · intro finalEven
          have contradiction : orbit N k % 2 = 0 := by simpa using finalEven
          exact (notEven contradiction).elim

theorem runsPlusOddsLeClock {N k : Nat} (finalEven : orbit N (k - 1) % 2 = 0) :
    oddRuns N k + oddCount N k ≤ k := by
  have runsBound := (runEvenBounds N k).2 finalEven
  have counts := oddEvenCount N k
  omega

theorem runsPlusOddsLeClockOfFirst {N k : Nat} (first : FirstContraction N k) :
    oddRuns N k + oddCount N k ≤ k := by
  cases k with
  | zero =>
      have positive := first_contraction_pos first
      omega
  | succ t =>
      apply runsPlusOddsLeClock
      simpa using first_contraction_last_even first

/-- Below 156 odd steps, the coefficient clock has fewer than 92 even slots. -/
theorem smallClockGap {d : Nat} (small : d < 156) : clockOfOdds d < d + 92 := by
  have split : d + (155 - d) = 155 := by omega
  have powerBound : 3 ^ d * 2 ^ (155 - d) ≤ 3 ^ 155 := by
    calc
      _ ≤ 3 ^ d * 3 ^ (155 - d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
      _ = 3 ^ 155 := by rw [← Nat.pow_add, split]
  have threshold : 3 ^ 155 < 2 ^ 246 := by decide
  have raw : 3 ^ d < 2 ^ (d + 91) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (155 - d))
    calc
      3 ^ d * 2 ^ (155 - d) ≤ 3 ^ 155 := powerBound
      _ < 2 ^ 246 := threshold
      _ = 2 ^ (d + 91) * 2 ^ (155 - d) := by
        rw [← Nat.pow_add]
        congr 1
        omega
  have nonzero : 3 ^ d ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have logBound : Nat.log2 (3 ^ d) < d + 91 :=
    (Nat.log2_lt nonzero).2 raw
  unfold clockOfOdds
  omega

theorem oddsAtLeast156 {N k d : Nat} (first : FirstContraction N k)
    (runs : oddRuns N k = 92) (odds : oddCount N k = d) : 156 ≤ d := by
  have slots := runsPlusOddsLeClockOfFirst first
  rw [runs, odds] at slots
  have clock := clockOfFirst first odds
  by_contra tooSmall
  have gap := smallClockGap (show d < 156 by omega)
  rw [clock] at slots
  omega

theorem clockAtLeast248 {N k d : Nat} (first : FirstContraction N k)
    (lower : 156 ≤ d) (odds : oddCount N k = d) : 248 ≤ k := by
  have p3 : 3 ^ 156 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) lower
  have base : 2 ^ 247 ≤ 3 ^ 156 := by decide
  by_contra tooShort
  have p2 : 2 ^ k ≤ 2 ^ 247 := Nat.pow_le_pow_right (by decide) (by omega)
  have impossible : 2 ^ k ≤ 3 ^ d := p2.trans (base.trans p3)
  exact (Nat.not_le_of_gt (by simpa only [odds] using first.1)) impossible

def floors100k : List Nat := List.replicate 92 smallHeight

theorem floors100kLength : floors100k.length = 92 := by decide

theorem productFloors100k : product floors100k = smallHeight ^ 92 := by decide

theorem shiftedProductFloors100k :
    shiftedProduct floors100k = (smallHeight + 1) ^ 92 := by decide

private theorem productPositive (xs : List Nat) (positive : ∀ x ∈ xs, 0 < x) :
    0 < product xs := by
  induction xs with
  | nil => decide
  | cons x tail ih =>
      exact Nat.mul_pos (positive x List.mem_cons_self)
        (ih (fun y hy => positive y (List.mem_cons_of_mem _ hy)))

/-- Large-seed branch at the new threshold.  Physical admission, the exact
clock and all 92 run starts refer to the same original `N`. -/
theorem noNondecrease100k {N k d : Nat} (base : smallHeight ≤ N)
    (first : FirstContraction N k) (runs : oddRuns N k = 92)
    (odds : oddCount N k = d) (paid : PaidAt smallHeight d) :
    ¬ N ≤ orbit N k := by
  intro nondecrease
  let xs := chronologicalHeights N k
  have len : xs.length = 92 := by
    simp only [xs, chronologicalHeights, List.length_map,
      Terras88.valleyTimes_length, runs]
  have lower : ∀ x ∈ xs, smallHeight ≤ x := by
    intro x hx
    exact base.trans (Terras90Q0Price.chronological_lower first x hx)
  have posN : 0 < N := (by decide : 0 < smallHeight).trans_le base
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
  have shape : xs.length = floors100k.length := by rw [len, floors100kLength]
  have above : ∀ pair ∈ xs.zip floors100k, pair.2 ≤ pair.1 := by
    intro pair mem
    obtain ⟨i, hi, item⟩ := List.mem_iff_getElem.mp mem
    have bounds : i < xs.length ∧ i < floors100k.length := by
      simpa only [List.length_zip, Nat.lt_min] using hi
    rw [List.getElem_zip] at item
    rw [← item]
    rw [show floors100k[i]'bounds.2 = smallHeight by
      unfold floors100k
      rw [List.getElem_replicate]]
    exact lower _ (List.getElem_mem bounds.1)
  have positive : 0 < product xs :=
    productPositive xs (fun x hx =>
      Nat.lt_of_lt_of_le (by decide : 0 < smallHeight) (lower x hx))
  have strict : 3 ^ d * shiftedProduct floors100k <
      2 ^ k * product floors100k := by
    have clock := clockOfFirst first odds
    simpa only [shiftedProductFloors100k, productFloors100k, clock] using paid
  exact TerrasDisplacement.excludeFromEnvelope shape above positive budget strict

/-- Exact external premise represented by the Nexo finite control: every
first coefficient crossing below `100000` occurs by clock 135. -/
def SmallClockControl : Prop :=
  ∀ N k, 2 ≤ N → N < smallHeight → FirstContraction N k → k ≤ 135

/-- Version that consumes the explicit Nexo small-range premise. -/
theorem firstDescentWithSmallControl (smallControl : SmallClockControl)
    {N k : Nat} (seed : 2 ≤ N) (first : FirstContraction N k)
    (runs : oddRuns N k = 92) (upper : oddCount N k ≤ 2300) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ (oddCount N k) * N + additive N k := by
  let d := oddCount N k
  have odds : oddCount N k = d := rfl
  have lower : 156 ≤ d := oddsAtLeast156 first runs odds
  have paid : PaidAt smallHeight d := paid100k lower upper
  have long : 248 ≤ k := clockAtLeast248 first lower odds
  refine ⟨?_, fun _ h => prior_no_descent first h, exact_book N k⟩
  by_cases small : N < smallHeight
  · have short : k ≤ 135 := smallControl N k seed small first
    omega
  · exact Nat.lt_of_not_ge
      (noNondecrease100k (by omega) first runs odds paid)

/-- Consumer-contained version: no new Nexo premise is added; the already
sealed finite-range field in `TerrasUniform91.Inputs` pays the small branch. -/
theorem firstDescentFromInputs (input : TerrasUniform91.Inputs)
    {N k : Nat} (seed : 2 ≤ N) (first : FirstContraction N k)
    (runs : oddRuns N k = 92) (upper : oddCount N k ≤ 2300) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ (oddCount N k) * N + additive N k := by
  let d := oddCount N k
  have odds : oddCount N k = d := rfl
  have lower : 156 ≤ d := oddsAtLeast156 first runs odds
  have paid : PaidAt smallHeight d := paid100k lower upper
  refine ⟨?_, fun _ h => prior_no_descent first h, exact_book N k⟩
  by_cases small : N ≤ smallHeight
  · exact input.base.finiteRange N k seed
      (small.trans (by decide : smallHeight ≤ verifiedHeight)) first
  · exact Nat.lt_of_not_ge
      (noNondecrease100k (by omega) first runs odds paid)

/-- Integration with the sealed 91-run consumer.  Weaver is consumed only in
the inherited `≤91` branch; the exact 92-run branch uses the new envelope. -/
theorem firstDescentAtMost92FromWeaver (input : TerrasUniform91.Inputs)
    (weaver86 : TerrasUniformFirstDescent.Weaver86) {N k : Nat}
    (seed : 2 ≤ N) (first : FirstContraction N k)
    (runs : oddRuns N k ≤ 92) (upper : oddCount N k ≤ 2300) :
    orbit N k < N ∧ (∀ j < k, N ≤ orbit N j) ∧
      2 ^ k * orbit N k = 3 ^ (oddCount N k) * N + additive N k := by
  by_cases old : oddRuns N k ≤ 91
  · exact TerrasUniform91.firstDescentAtMost91FromWeaver input weaver86 seed first old
  · exact firstDescentFromInputs input seed first (by omega) upper

end Terras92Bounded2300

#print axioms Terras92Bounded2300.paid100k
#print axioms Terras92Bounded2300.oddsAtLeast156
#print axioms Terras92Bounded2300.firstDescentWithSmallControl
#print axioms Terras92Bounded2300.firstDescentFromInputs
#print axioms Terras92Bounded2300.firstDescentAtMost92FromWeaver
