import Mer325
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section
namespace Mer326
open Filter TerrasClock
open scoped Topology Classical

def Invariant (P : Nat → Prop) := ∀ n, P n ↔ P (shortcut n)
def BoundedGaps (P : Nat → Prop) := ∃ J : Nat, ∀ n : Nat, ∃ j ≤ J, P (n+j)

def frontier (P : Nat → Prop) (a N : Nat) :=
  (Finset.range N).filter (fun t => ¬(P (a+t) ↔ P (a+t+1)))
def missing (P : Nat → Prop) (a N : Nat) :=
  (Finset.range N).filter (fun t => ¬P (a+t))
def holes (P : Nat → Prop) (a N J : Nat) :=
  (Finset.range N).filter (fun t => ∀ j ≤ J, ¬P (a+t+j))

variable {P : Nat → Prop}

theorem orbitLabel (inv : Invariant P) (n k : Nat) : P n ↔ P (orbit n k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (inv _)

theorem frontier_subset (inv : Invariant P) (a N : Nat) :
    frontier P a N ⊆ Mer325.bad (fun n => n+1) id a N := by
  intro t ht
  obtain ⟨lt,diff⟩ := Finset.mem_filter.mp ht
  refine (Mer325.mem_bad _ _ _ _ _).mpr ⟨Finset.mem_range.mp lt,?_⟩
  intro k hit
  change orbit (a+t+1) k = orbit (a+t) k at hit
  apply diff
  exact (orbitLabel inv (a+t) k).trans
    ((iff_of_eq (congrArg P hit.symm)).trans (orbitLabel inv (a+t+1) k).symm)

theorem frontierUniform (inv : Invariant P) (ε : ℝ) (pos : 0<ε) :
    ∃ k : Nat, ∀ a N : Nat, 2^k≤N → ((frontier P a N).card:ℝ) ≤ ε*N := by
  obtain ⟨k,h⟩ := Mer325.neighbors 1 ε pos
  refine ⟨k,?_⟩
  intro a N size
  have b := (Finset.card_le_card (frontier_subset inv a N)).trans
    (Mer325.bad_le _ _ _ _ k)
  exact le_trans (by exact_mod_cast b) (h a N size)

-- The new position may be beyond the original window; shift its entire start.
theorem lost (P : Nat → Prop) (a N J : Nat) :
    holes P a N J ⊆ holes P a N (J+1) ∪ frontier P (a+J) N := by
  intro t ht
  obtain ⟨lt,h⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_union.mpr
  by_cases e : P (a+t+(J+1))
  · refine Or.inr (Finset.mem_filter.mpr ⟨lt,?_⟩)
    rw [show a+J+t=a+t+J by omega, Nat.add_assoc (a+t) J 1]
    exact fun f => h J le_rfl (f.mpr e)
  · refine Or.inl (Finset.mem_filter.mpr ⟨lt,?_⟩)
    intro j hj
    rcases (show j≤J ∨ j=J+1 by omega) with l|rfl
    · exact h j l
    · exact e

theorem gapBound (P : Nat → Prop) (a N J : Nat) :
    (missing P a N).card ≤ (holes P a N J).card +
      ∑ j ∈ Finset.range J, (frontier P (a+j) N).card := by
  induction J with
  | zero => simp [holes,missing]
  | succ J ih =>
    have e := (Finset.card_le_card (lost P a N J)).trans (Finset.card_union_le _ _)
    rw [Finset.sum_range_succ]
    omega

theorem gapUniform (inv : Invariant P) (J : Nat) (ε : ℝ) (pos : 0<ε) :
    ∃ k : Nat, ∀ a N : Nat, 2^k≤N →
      ((missing P a N).card:ℝ) ≤ (holes P a N J).card + ε*N := by
  let δ := ε/((J:ℝ)+1)
  have dp : 0<δ := by unfold δ; positivity
  obtain ⟨k,h⟩ := frontierUniform inv δ dp
  refine ⟨k,?_⟩
  intro a N size
  have total : ((∑ j ∈ Finset.range J, (frontier P (a+j) N).card : Nat):ℝ) ≤
      (J:ℝ)*(δ*N) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _j ∈ Finset.range J, δ*N := Finset.sum_le_sum (fun j _ => h (a+j) N size)
      _ = _ := by simp
  have e : δ*((J:ℝ)+1)=ε := div_mul_cancel₀ _ (by positivity)
  have le : (J:ℝ)*δ ≤ ε := by linarith
  have g := Nat.cast_le (α:=ℝ) |>.mpr (gapBound P a N J)
  rw [Nat.cast_add] at g
  linarith only [g,total,mul_le_mul_of_nonneg_right le (Nat.cast_nonneg N : (0:ℝ)≤N)]

theorem missingUniform (inv : Invariant P) (bg : BoundedGaps P)
    (ε : ℝ) (pos : 0<ε) :
    ∃ k : Nat, ∀ a N : Nat, 2^k≤N → ((missing P a N).card:ℝ) ≤ ε*N := by
  obtain ⟨J,hit⟩ := bg
  obtain ⟨k,h⟩ := gapUniform inv J ε pos
  refine ⟨k,?_⟩
  intro a N size
  have empty : holes P a N J = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨j,l,e⟩ := hit (a+t)
    exact (Finset.mem_filter.mp ht).2 j l e
  simpa only [empty,Finset.card_empty,Nat.cast_zero,zero_add] using h a N size

def worst (P : Nat → Prop) (N : Nat) : ℝ :=
  ⨆ a : Nat, ((missing P a N).card:ℝ)/N

theorem banachZero (inv : Invariant P) (bg : BoundedGaps P) :
    Tendsto (worst P) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  obtain ⟨k,h⟩ := missingUniform inv bg (ε/2) (by positivity)
  refine ⟨2^k,?_⟩
  intro N size
  have n : 0<N := lt_of_lt_of_le (by positivity) size
  have upper (a : Nat) : ((missing P a N).card:ℝ)/N ≤ ε/2 :=
    (div_le_iff₀ (by positivity : 0<(N:ℝ))).mpr (h a N size)
  have low : 0 ≤ worst P N := by
    have bdd : BddAbove (Set.range (fun a => ((missing P a N).card:ℝ)/N)) := by
      refine ⟨ε/2,?_⟩
      rintro _ ⟨a,rfl⟩
      exact upper a
    exact le_trans (by positivity) (le_ciSup bdd 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg low]
  exact lt_of_le_of_lt (ciSup_le upper) (by linarith)

theorem fullWindow (no : ¬BoundedGaps P) (N : Nat) :
    ∃ a, missing P a N = Finset.range N := by
  unfold BoundedGaps at no
  push_neg at no
  obtain ⟨a,h⟩ := no N
  refine ⟨a,Finset.filter_true_of_mem ?_⟩
  intro t ht
  exact h t (Finset.mem_range.mp ht).le

theorem worstOne (no : ¬BoundedGaps P) (N : Nat) (pos : 0<N) : worst P N=1 := by
  have upper (a : Nat) : ((missing P a N).card:ℝ)/N ≤ 1 := by
    apply (div_le_one (by positivity : 0<(N:ℝ))).mpr
    have h : (missing P a N).card ≤ N :=
      (Finset.card_filter_le _ _).trans (Finset.card_range N).le
    exact_mod_cast h
  have bdd : BddAbove (Set.range (fun a => ((missing P a N).card:ℝ)/N)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,rfl⟩
    exact upper a
  obtain ⟨a,h⟩ := fullWindow no N
  have b := le_ciSup bdd a
  rw [h,Finset.card_range,div_self (by positivity)] at b
  exact le_antisymm (ciSup_le upper) b

theorem criterion (inv : Invariant P) :
    Tendsto (worst P) atTop (𝓝 0) ↔ BoundedGaps P := by
  refine ⟨fun h => ?_,banachZero inv⟩
  by_contra no
  have one : Tendsto (worst P) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:Nat)] with N pos
    exact (worstOne no N pos).symm
  exact zero_ne_one (tendsto_nhds_unique h one)

end Mer326
