import DensityConsumer.Finite

/-!
Typed boundary to the analytic sources. None of `UniformMoment` or `SourceSupply`
is asserted as a theorem here. In particular, this is NOT a formalization of
Tao's oscillation theorem, the quadratic-energy argument, or Mazur Proposition 3.1.

The residue map is the explicit affine map from the paper. Residue multiplicity,
path extraction, no-return seeds and uniform moments remain visible inputs.
No arbitrary proposition can stand in for the desired counting conclusion.
-/

open scoped BigOperators

namespace DensityConsumer

/-- Ordinary (not accelerated) Collatz dynamics, including a harmless value at zero. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Eventual reachability, without a bound on intermediate orbit heights. -/
def Reaches (n a : ℕ) : Prop := ∃ t : ℕ, (collatzStep^[t]) n = a

theorem reaches_trans {n r a : ℕ} (hn : Reaches n r) (hr : Reaches r a) :
    Reaches n a := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hr
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply, hi, hj]

def NoReturn (r : ℕ) : Prop := ∀ t : ℕ, 0 < t → (collatzStep^[t]) r ≠ r

structure ReferenceFamily where
  rho : (k : ℕ) → Fin (3 ^ k) → ℝ
  nonneg : ∀ k z, 0 ≤ rho k z

/-- Whole-residue (additive Haar) normalization, not an average over units. -/
def UniformMoment (F : ReferenceFamily) (A : ℝ) : Prop :=
  ∀ k, 1 ≤ k → (∑ z, F.rho k z ^ (3 / 2 : ℝ)) ≤ A * (3 ^ k : ℕ)

def affineResidue (k j n : ℕ) : Fin (3 ^ k) :=
  ⟨(4 ^ j * n + (4 ^ j - 1) / 3) % (3 ^ k), Nat.mod_lt _ (by positivity)⟩

structure SourceWindow (F : ReferenceFamily) (r : ℕ) (X : ℝ) where
  k : ℕ
  k_pos : 1 ≤ k
  modulus_le_scale : ((3 ^ k : ℕ) : ℝ) ≤ X
  sources : Finset ℕ
  J : ℕ
  v : ℕ → ℝ
  window : ∀ n ∈ sources, X ≤ (n : ℝ) ∧ (n : ℝ) < 32 * X
  reaches_seed : ∀ n ∈ sources, Reaches n r
  weight_nonneg : ∀ n ∈ sources, 0 ≤ v n
  weight_le : ∀ n ∈ sources, v n ≤ (r : ℝ) / X
  multiplicity : ∀ j ∈ Finset.range (J + 1), ∀ z : Fin (3 ^ k),
    ((sources.filter fun n => affineResidue k j n = z).card : ℝ) ≤
      33 * X / (3 ^ k : ℕ)
  selected_mass : (2 / 3 : ℝ) ≤ ∑ n ∈ sources, v n *
    ∑ j ∈ Finset.range (J + 1), (1 / 4 : ℝ) ^ j * F.rho k (affineResidue k j n)

structure SeedFor (a : ℕ) (K : ℝ) where
  root : ℕ
  positive : 0 < root
  odd : root % 2 = 1
  bound : (root : ℝ) ≤ K * a
  reaches_target : Reaches root a
  no_return : NoReturn root

/-- Explicit external obligation: seeds, distinct sources, weights and fiber bounds.
There is no assumption about density or the cardinality lower bound to be proved. -/
def SourceSupply (F : ReferenceFamily) (K : ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a → ∃ seed : SeedFor a K,
    ∃ H : ℝ, ∀ X : ℝ, H < X → Nonempty (SourceWindow F seed.root X)

theorem SourceWindow.local_moment {F : ReferenceFamily} {r : ℕ} {X A : ℝ}
    (W : SourceWindow F r X) (hX : 0 < X) (hm : UniformMoment F A)
    (j : ℕ) (hj : j ∈ Finset.range (W.J + 1)) :
    (∑ n ∈ W.sources, F.rho W.k (affineResidue W.k j n) ^ (3 / 2 : ℝ)) ≤
      33 * A * X := by
  have hQ : (0 : ℝ) < (3 ^ W.k : ℕ) := by positivity
  have h := moment_on_fibers W.sources (affineResidue W.k j) (F.rho W.k)
    (A := A) (B := 33 * X / (3 ^ W.k : ℕ)) (by positivity) (F.nonneg W.k)
    (hm W.k W.k_pos) (W.multiplicity j hj)
  convert h using 1
  field_simp
  ring

theorem SourceWindow.cardinality_lower_bound {F : ReferenceFamily} {r : ℕ} {X A : ℝ}
    (W : SourceWindow F r X) (hX : 0 < X) (hr : 0 < r) (hA : 0 < A)
    (hm : UniformMoment F A) :
    X / (8 * (r : ℝ) ^ 3 * (33 * A) ^ 2) ≤ (W.sources.card : ℝ) := by
  exact selected_mass_cardinality W.sources (Finset.range (W.J + 1)) W.v
    (fun j => (1 / 4 : ℝ) ^ j) (fun j n => F.rho W.k (affineResidue W.k j n))
    hA (by exact_mod_cast hr) hX (by intros; positivity) (geometric_weights_le W.J)
    (by intros; apply F.nonneg) (W.local_moment hX hm) W.weight_le W.selected_mass

noncomputable def predecessorsBelow (a Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range Y).filter fun n => 0 < n ∧ Reaches n a

theorem SourceWindow.sources_subset_predecessors {F : ReferenceFamily} {r a Y : ℕ}
    (W : SourceWindow F r ((Y : ℝ) / 32)) (hY : 0 < Y) (hra : Reaches r a) :
    W.sources ⊆ predecessorsBelow a Y := by
  classical
  intro n hn
  have hw := W.window n hn
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hw.1
  have hnY : n < Y := by exact_mod_cast (show (n : ℝ) < Y by linarith [hw.2])
  simp only [predecessorsBelow, Finset.mem_filter, Finset.mem_range]
  exact ⟨hnY, by exact_mod_cast hn0, reaches_trans (W.reaches_seed n hn) hra⟩

theorem SourceWindow.cutoff_lower_bound {F : ReferenceFamily} {r a Y : ℕ} {A : ℝ}
    (W : SourceWindow F r ((Y : ℝ) / 32)) (hY : 0 < Y) (hr : 0 < r)
    (hA : 0 < A) (hm : UniformMoment F A) (hra : Reaches r a) :
    (Y : ℝ) / (256 * (r : ℝ) ^ 3 * (33 * A) ^ 2) ≤
      ((predecessorsBelow a Y).card : ℝ) := by
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hc := W.cardinality_lower_bound (by positivity) hr hA hm
  have hs : (W.sources.card : ℝ) ≤ (predecessorsBelow a Y).card := by
    exact_mod_cast Finset.card_le_card (W.sources_subset_predecessors hY hra)
  have he : (Y : ℝ) / (256 * (r : ℝ) ^ 3 * (33 * A) ^ 2) =
      ((Y : ℝ) / 32) / (8 * (r : ℝ) ^ 3 * (33 * A) ^ 2) := by ring
  rw [he]
  exact hc.trans hs

end DensityConsumer
