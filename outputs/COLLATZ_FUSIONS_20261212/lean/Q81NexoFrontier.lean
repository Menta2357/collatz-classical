import Front4bB8Debt

namespace CollatzCharacterBridge.Q81NexoFrontier

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open Front4bB8Debt (Admitted)

set_option maxHeartbeats 800000

/-- Exact additive of `(1,1,1,4,3,1), 1^r, 3`. -/
def tailCost (r : Nat) : Nat := 12123 * 3^r - 4096 * 2^r

theorem tailCost_identity (r : Nat) :
    tailCost r + 4096 * 2^r = 12123 * 3^r := by
  have hpow : (2 : Nat)^r ≤ 3^r := Nat.pow_le_pow_left (by decide) r
  have hsub : 4096 * 2^r ≤ 12123 * 3^r := by omega
  dsimp [tailCost]
  exact Nat.sub_add_cancel hsub

theorem first_six_costs :
    tailCost 0 = 8027 ∧ tailCost 1 = 28177 ∧
    tailCost 2 = 92723 ∧ tailCost 3 = 294553 ∧
    tailCost 4 = 916427 ∧ tailCost 5 = 2814817 := by
  decide

private theorem cost_from_parts (r : Nat) :
    3 * (3^r * 1993 + 2^11 * (3^r - 2^r)) + 2^(11+r) = tailCost r := by
  have hpow : (2 : Nat)^r ≤ 3^r := Nat.pow_le_pow_left (by decide) r
  have hdiff : (3^r - 2^r) + 2^r = 3^r := Nat.sub_add_cancel hpow
  have hid := tailCost_identity r
  have hexp : 2^(11+r) = 2048 * 2^r := by
    rw [Nat.pow_add]
  rw [hexp]
  change 3 * (3^r * 1993 + 2048 * (3^r - 2^r)) + 2048 * 2^r = tailCost r
  omega

/-- The valuation word is an input about the real orbit, not an activation claim. -/
theorem physical_tail {Q X R r : Nat} (qpos : 0 < Q) (qodd : Q % 2 = 1)
    (pref : Segment Q X 6 11 1993) (ones : Ones X r)
    (last : Segment (orbit X r) R 1 3 1) :
    Segment Q R (r+7) (r+14) (tailCost r) := by
  have xpos : 0 < X := by
    have h := pref.book
    change 2048 * X = 729 * Q + 1993 at h
    omega
  have xodd : X % 2 = 1 := by
    rw [← A2Header.physical_endpoint pref.physical]
    exact orbit_odd Q qodd 6
  have run := A2HalfAdaptive.ones_segment X r xpos xodd ones
  have joined := compose (compose pref run) last
  have hj : 6 + r + 1 = r + 7 := by omega
  have hs : 11 + r + 3 = r + 14 := by omega
  simpa only [Nat.pow_one, Nat.mul_one, hj, hs, cost_from_parts] using joined

private theorem slope_strict (r : Nat) (long : 5 ≤ r) :
    2^(r+14) < 3^(r+7) := by
  let k := r - 5
  have hr : r = 5 + k := by dsimp [k]; omega
  have hpow : (2 : Nat)^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
  have hpos : 0 < (2 : Nat)^k := Nat.pow_pos (by decide)
  have hcalc : 2^19 * 2^k < 3^12 * 3^k := by
    change 524288 * 2^k < 531441 * 3^k
    omega
  calc
    2^(r+14) = 2^19 * 2^k := by
      rw [hr, show 5+k+14=19+k by omega, Nat.pow_add]
    _ < 3^12 * 3^k := hcalc
    _ = 3^(r+7) := by
      rw [hr, show 5+k+7=12+k by omega, Nat.pow_add]

private theorem short_constants (r : Nat) (short : r ≤ 4) :
    2^(r+14) ≤ 8*3^(r+7) ∧
    10*3^(r+7) ≤ 7*2^(r+14) ∧
    tailCost r ≤ 4*2^(r+14) := by
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  rcases cases with h|h|h|h|h
  · subst r; decide
  · subst r; decide
  · subst r; decide
  · subst r; decide
  · subst r; decide

private theorem short_bounds {N Q R r : Nat} (large : 32 ≤ N)
    (bandLo : 8*N ≤ Q) (bandHi : Q < 9*N) (short : r ≤ 4)
    (book : 2^(r+14)*R = 3^(r+7)*Q + tailCost r) :
    N ≤ R ∧ R < 8*N ∧ R < Q := by
  obtain ⟨lowerSlope, upperSlope, costBound⟩ := short_constants r short
  let d := 2^(r+14)
  let f := 3^(r+7)
  let c := tailCost r
  have dpos : 0 < d := Nat.pow_pos (by decide)
  have dlo : d ≤ 8*f := lowerSlope
  have fhi : 10*f ≤ 7*d := upperSlope
  have chi : c ≤ 4*d := costBound
  have eqbook : d*R = f*Q+c := book
  have hlow : d*N ≤ d*R := by
    calc
      d*N ≤ (8*f)*N := Nat.mul_le_mul_right N dlo
      _ = f*(8*N) := by ac_rfl
      _ ≤ f*Q := Nat.mul_le_mul_left f bandLo
      _ ≤ f*Q+c := Nat.le_add_right _ _
      _ = d*R := eqbook.symm
  have nr : N ≤ R := Nat.le_of_mul_le_mul_left hlow dpos
  have hten : d*(10*R) ≤ d*(7*Q+40) := by
    calc
      d*(10*R) = 10*(d*R) := by ac_rfl
      _ = 10*(f*Q+c) := by rw [eqbook]
      _ = (10*f)*Q+10*c := by rw [Nat.mul_add]; ac_rfl
      _ ≤ (7*d)*Q+10*(4*d) :=
        Nat.add_le_add (Nat.mul_le_mul_right Q fhi) (Nat.mul_le_mul_left 10 chi)
      _ = d*(7*Q+40) := by
        calc
          (7*d)*Q+10*(4*d) = (7*Q)*d+(10*4)*d := by ac_rfl
          _ = (7*Q)*d+40*d := by rw [show (10:Nat)*4=40 by decide]
          _ = (7*Q+40)*d := by rw [Nat.add_mul]
          _ = d*(7*Q+40) := by ac_rfl
  have hbound : 10*R ≤ 7*Q+40 := Nat.le_of_mul_le_mul_left hten dpos
  have qmin : 256 ≤ Q := by omega
  exact ⟨nr, by omega, by omega⟩

/-- Conditional boundary: short runs return to B8; long runs exceed the old pivot. -/
theorem frontier {N Q X R j S B r : Nat}
    (large : 32 ≤ N) (bandLo : 8*N ≤ Q) (bandHi : Q < 9*N)
    (_phaseQ : Q % 27 = 2) (origin : Segment N Q j S B)
    (pref : Segment Q X 6 11 1993) (ones : Ones X r)
    (last : Segment (orbit X r) R 1 3 1) :
    Segment N R (j+(r+7)) (S+(r+14))
      (3^(r+7)*B + 2^S*tailCost r) ∧
    R % 9 = 2 ∧
    (r ≤ 4 → Admitted N R ∧ R-N < Q-N) ∧
    (5 ≤ r → Q < R) := by
  have qpos : 0 < Q := by omega
  have qodd : Q % 2 = 1 := by
    have h := pref.book
    change 2048 * X = 729 * Q + 1993 at h
    omega
  have tail := physical_tail qpos qodd pref ones last
  have whole := compose origin tail
  have xphase : X % 9 = 8 := by
    have h := pref.book
    change 2048 * X = 729 * Q + 1993 at h
    omega
  have runPhase : ∀ i : Nat, i ≤ r → (orbit X i) % 9 = 8 := by
    intro i
    induction i with
    | zero => intro _; simpa using xphase
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have stepBook := ones i (by omega)
      omega
  have rphase : R % 9 = 2 := by
    have before := runPhase r (Nat.le_refl r)
    have h := last.book
    change 8 * R = 3 * orbit X r + 1 at h
    omega
  have rodd : R % 2 = 1 := by
    rw [← A2Header.physical_endpoint last.physical]
    exact step_odd _
  have short : r ≤ 4 → Admitted N R ∧ R-N < Q-N := by
    intro hshort
    have bounds := short_bounds large bandLo bandHi hshort tail.book
    exact ⟨⟨bounds.1, bounds.2.1, rodd, rphase⟩,
      Nat.sub_lt_sub_right bounds.1 bounds.2.2⟩
  have long : 5 ≤ r → Q < R := by
    intro hlong
    have slope := slope_strict r hlong
    have product : 2^(r+14)*Q < 2^(r+14)*R := by
      calc
        _ < 3^(r+7)*Q := Nat.mul_lt_mul_of_pos_right slope qpos
        _ ≤ 3^(r+7)*Q + tailCost r := Nat.le_add_right _ _
        _ = 2^(r+14)*R := tail.book.symm
    exact Nat.lt_of_mul_lt_mul_left product
  exact ⟨whole, rphase, short, long⟩

end CollatzCharacterBridge.Q81NexoFrontier
