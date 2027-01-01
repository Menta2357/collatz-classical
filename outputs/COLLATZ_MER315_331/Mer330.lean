import Mer329

namespace Mer330
open Filter Mer326 Mer329
open scoped Topology Classical

def NaturalFull (P : Nat → Prop) : Prop :=
  Tendsto (fun N : Nat => ((missing P 0 N).card : ℝ) / N) atTop (𝓝 0)

def FewHoles (P : Nat → Prop) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ J N₀ : Nat, ∀ N ≥ N₀,
    ((holes P 0 N J).card : ℝ) ≤ ε*N

-- The certificate can change with N. Its last relevant input is N-1+J.
def Certified (P : Nat → Prop) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ J N₀ : Nat, ∀ N ≥ N₀, ∃ Q : Nat → Prop,
    (∀ x < N+J, Q x → P x) ∧ ((holes Q 0 N J).card : ℝ) ≤ ε*N

variable {P Q : Nat → Prop}

theorem subsetMissing (P : Nat → Prop) (N J : Nat) :
    holes P 0 N J ⊆ missing P 0 N := by
  intro t ht
  obtain ⟨lt,h⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨lt,by simpa using h 0 (Nat.zero_le J)⟩

theorem certificateSubset (N J : Nat) (ok : ∀ x < N+J, Q x → P x) :
    holes P 0 N J ⊆ holes Q 0 N J := by
  intro t ht
  obtain ⟨lt,h⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨lt,?_⟩
  intro j hj q
  have l := Finset.mem_range.mp lt
  exact h j hj (ok _ (by omega) q)

theorem certifiedFew (cert : Certified P) : FewHoles P := by
  intro ε pos
  obtain ⟨J,M,h⟩ := cert ε pos
  refine ⟨J,M,?_⟩
  intro N hn
  obtain ⟨Q,ok,b⟩ := h N hn
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (certificateSubset N J ok))) b

theorem necessary (h : NaturalFull P) : FewHoles P := by
  intro ε pos
  obtain ⟨M,g⟩ := Metric.tendsto_atTop.mp h ε pos
  refine ⟨0,M+1,?_⟩
  intro N hn
  have np : 0<N := by omega
  have e := g N (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at e
  have b := (div_lt_iff₀ (by positivity : 0<(N:ℝ))).mp e
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (subsetMissing P N 0))) b.le

theorem sufficient (inv : Invariant P) (h : FewHoles P) : NaturalFull P := by
  apply Metric.tendsto_atTop.mpr
  intro ε pos
  have small : 0<ε/3 := by positivity
  obtain ⟨J,M,g⟩ := h _ small
  obtain ⟨k,b⟩ := gapUniform inv J _ small
  refine ⟨max M (2^k),?_⟩
  intro N hn
  obtain ⟨l,r⟩ := max_le_iff.mp hn
  have np : 0<N := lt_of_lt_of_le (by positivity) r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity : 0<(N:ℝ))).mpr
  have ep : 0<ε*(N:ℝ) := by positivity
  linarith only [g N l,b 0 N r,ep]

theorem naturalIff (inv : Invariant P) : NaturalFull P ↔ FewHoles P :=
  ⟨necessary,sufficient inv⟩

theorem certifiedFull (inv : Invariant P) (h : Certified P) : NaturalFull P :=
  sufficient inv (certifiedFew h)

theorem uniformIff (inv : Invariant P) :
    Tendsto (worst P) atTop (𝓝 0) ↔ ∀ x : Nat, 0<x → P x :=
  (criterion inv).trans (gapsIff inv)

theorem hitsNatural : NaturalFull HitsOne ↔ FewHoles HitsOne :=
  naturalIff hitsInvariant

theorem hitsCertified (h : Certified HitsOne) : NaturalFull HitsOne :=
  certifiedFull hitsInvariant h

theorem hitsUniform :
    Tendsto (worst HitsOne) atTop (𝓝 0) ↔
      ∀ x : Nat, 0<x → ∃ t : Nat, TerrasClock.orbit x t=1 :=
  uniformIff hitsInvariant

end Mer330
