import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite analytic consumer, independent of any external Collatz theorem.
This file proves inequalities from typed finite data. It neither postulates nor
proves the Tao moment estimate or the Mazur source-selection theorem.
-/

open scoped BigOperators

namespace DensityConsumer

theorem geometric_weights_le (J : ℕ) :
    (∑ j ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ j) ≤ 4 / 3 := by
  have h := geom_sum_mul (1 / 4 : ℝ) (J + 1)
  have hp : 0 ≤ (1 / 4 : ℝ) ^ (J + 1) := by positivity
  nlinarith

/-- The normalization here is the sum over ALL Q residues, not just units. -/
theorem moment_on_fibers {ι : Type*} (S : Finset ι) {Q : ℕ}
    (g : ι → Fin Q) (rho : Fin Q → ℝ) {A B : ℝ}
    (hB : 0 ≤ B) (hrho : ∀ z, 0 ≤ rho z)
    (hm : (∑ z, rho z ^ (3 / 2 : ℝ)) ≤ A * Q)
    (hf : ∀ z, ((S.filter fun i => g i = z).card : ℝ) ≤ B) :
    (∑ i ∈ S, rho (g i) ^ (3 / 2 : ℝ)) ≤ B * (A * Q) := by
  classical
  rw [← Finset.sum_fiberwise' S g (fun z => rho z ^ (3 / 2 : ℝ))]
  calc
    _ = ∑ z, ((S.filter fun i => g i = z).card : ℝ) *
        rho z ^ (3 / 2 : ℝ) := by simp
    _ ≤ ∑ z, B * rho z ^ (3 / 2 : ℝ) := by
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (hf z) (Real.rpow_nonneg (hrho z) _)
    _ = B * ∑ z, rho z ^ (3 / 2 : ℝ) := by rw [Finset.mul_sum]
    _ ≤ B * (A * Q) := mul_le_mul_of_nonneg_left hm hB

theorem sum_le_card_third_mul_moment {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) {M : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hm : (∑ i ∈ S, f i ^ (3 / 2 : ℝ)) ≤ M) :
    (∑ i ∈ S, f i) ≤ (S.card : ℝ) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
  have h := Real.inner_le_weight_mul_Lp_of_nonneg S (p := (3 / 2 : ℝ))
    (by norm_num) (fun _ => 1) f (by intro; norm_num) hf
  norm_num at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _)
      hm (by norm_num)) (Real.rpow_nonneg (by positivity) _))

/-- Sum the individual Holder bounds; no infinite sum or disjointness is used. -/
theorem mixture_sum_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (w : κ → ℝ) (f : κ → ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hwSum : (∑ j ∈ T, w j) ≤ 4 / 3)
    (hf : ∀ j ∈ T, ∀ i, 0 ≤ f j i)
    (hm : ∀ j ∈ T, (∑ i ∈ S, f j i ^ (3 / 2 : ℝ)) ≤ M) :
    (∑ i ∈ S, ∑ j ∈ T, w j * f j i) ≤
      (4 / 3 : ℝ) * ((S.card : ℝ) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ T, w j * ∑ i ∈ S, f j i := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ T, w j * ((S.card : ℝ) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (sum_le_card_third_mul_moment S (f j) (hf j hj) (hm j hj)) (hw j hj)
    _ = (∑ j ∈ T, w j) * ((S.card : ℝ) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hwSum (by positivity)

theorem cube_rpow_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem cube_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- Exact scalar algebra retaining the constants 8 and 33. -/
theorem cardinal_algebra {N A R X : ℝ}
    (hN : 0 ≤ N) (hA : 0 < A) (hR : 0 < R) (hX : 0 < X)
    (h : (2 / 3 : ℝ) ≤ R / X * ((4 / 3 : ℝ) *
      (N ^ (1 / 3 : ℝ) * (33 * A * X) ^ (2 / 3 : ℝ)))) :
    X / (8 * R ^ 3 * (33 * A) ^ 2) ≤ N := by
  have hhalf : X / 2 ≤ R * N ^ (1 / 3 : ℝ) * (33 * A * X) ^ (2 / 3 : ℝ) := by
    have h' : (2 / 3 : ℝ) ≤
        ((4 / 3 : ℝ) * (R * N ^ (1 / 3 : ℝ) *
          (33 * A * X) ^ (2 / 3 : ℝ))) / X := by
      convert h using 1
      ring
    have := (le_div_iff₀ hX).mp h'
    linarith
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ X / 2) hhalf 3
  simp only [mul_pow, cube_rpow_third hN,
    cube_rpow_two_thirds (by positivity : 0 ≤ 33 * A * X)] at hc
  apply (div_le_iff₀ (by positivity : 0 < 8 * R ^ 3 * (33 * A) ^ 2)).mpr
  have hscaled : (X - N * (8 * R ^ 3 * (33 * A) ^ 2)) * X ^ 2 ≤ 0 := by
    nlinarith only [hc]
  have hz : (X - N * (8 * R ^ 3 * (33 * A) ^ 2)) * X ^ 2 ≤ 0 * X ^ 2 := by
    simpa using hscaled
  have := (mul_le_mul_right (sq_pos_of_pos hX)).mp hz
  linarith

/-- Finite selected mass and moment bounds imply an actual cardinality bound. -/
theorem selected_mass_cardinality {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (v : ι → ℝ) (w : κ → ℝ) (f : κ → ι → ℝ) {A R X : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hX : 0 < X)
    (hw : ∀ j ∈ T, 0 ≤ w j) (hwSum : (∑ j ∈ T, w j) ≤ 4 / 3)
    (hf : ∀ j ∈ T, ∀ i, 0 ≤ f j i)
    (hm : ∀ j ∈ T, (∑ i ∈ S, f j i ^ (3 / 2 : ℝ)) ≤ 33 * A * X)
    (hv : ∀ i ∈ S, v i ≤ R / X)
    (hmass : (2 / 3 : ℝ) ≤ ∑ i ∈ S, v i * ∑ j ∈ T, w j * f j i) :
    X / (8 * R ^ 3 * (33 * A) ^ 2) ≤ (S.card : ℝ) := by
  apply cardinal_algebra (by positivity) hA hR hX
  calc
    (2 / 3 : ℝ) ≤ _ := hmass
    _ ≤ ∑ i ∈ S, (R / X) * ∑ j ∈ T, w j * f j i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hv i hi)
        (Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) (hf j hj i))
    _ = (R / X) * (∑ i ∈ S, ∑ j ∈ T, w j * f j i) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mixture_sum_le S T w f (by positivity) hw hwSum hf hm) (by positivity)

end DensityConsumer
