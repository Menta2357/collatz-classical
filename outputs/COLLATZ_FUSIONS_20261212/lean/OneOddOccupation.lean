import OneOddDynamics
import Mathlib.Data.Finset.Prod

/-! Finite occupation of ORIGINAL sources, with the real Terras clock.
The one-odd dynamics are imported from the frozen first R21 module.
This module counts disjoint physical sources, supplies the bounded target
catalogue, and retains the R20 ledger for each individual original.
The horizon is a first-entry horizon; suffix certificates use H + R. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open scoped BigOperators

namespace CollatzOccupation
open CollatzLanding

/-- The exact R20 certified first-entry mass through actual time H. -/
noncomputable def A_H (I : Finset ℕ) (B H : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ u ∈ Finset.range H, certifiedRow I B u S

/-- The counted elements remain ORIGINAL n, even after coalescence. -/
noncomputable def certifiedOriginals (I : Finset ℕ) (B H : ℕ)
    (S : Finset ℕ) : Finset ℕ :=
  (Finset.range H).biUnion (fun u =>
    (arrivals I B u).filter (fun n => Collatz.terras_iter (u+1) n ∈ S))

private theorem arrival_firstEntry {I : Finset ℕ} {B u n : ℕ}
    (hn : n ∈ arrivals I B u) :
    FirstEntry I B (u+1) n (Collatz.terras_iter (u+1) n) := by
  obtain ⟨hl, hend⟩ := Finset.mem_filter.mp hn
  obtain ⟨hI, habove⟩ := mem_live_iff.mp hl
  exact ⟨hI, rfl, hend, fun i hi => habove i (by omega)⟩

theorem certifiedOriginals_card (I : Finset ℕ) (B H : ℕ)
    (S : Finset ℕ) (hB : 1 ≤ B) :
    (certifiedOriginals I B H S).card = A_H I B H S := by
  have hd : (Finset.range H).toSet.PairwiseDisjoint (fun u =>
      (arrivals I B u).filter (fun n => Collatz.terras_iter (u+1) n ∈ S)) := by
    intro u _hu v _hv huv
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have he := (firstEntry_unique
      (arrival_firstEntry (Finset.mem_filter.mp hn).1)
      (arrival_firstEntry (Finset.mem_filter.mp hm).1)).1
    exact huv (by omega)
  unfold certifiedOriginals A_H
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro u _hu
  exact (row_sum_targets I B u hB S).symm

theorem firstEntry_mem_certifiedOriginals {I S : Finset ℕ} {B H t n y : ℕ}
    (ht : 0 < t) (hH : t ≤ H) (he : FirstEntry I B t n y)
    (hy : y ∈ S) : n ∈ certifiedOriginals I B H S := by
  have ha := firstEntry_arrival ht he
  obtain ⟨harr, hend⟩ := Finset.mem_filter.mp ha
  apply Finset.mem_biUnion.mpr
  refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.mem_filter.mpr ⟨harr, by rw [hend]; exact hy⟩

/-- The strict upper band and nonzero residue are both properties of y. -/
noncomputable def upperTargets (B : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun y => 3*B < 4*y ∧ y%3 ≠ 0)

theorem mem_upperTargets {B y : ℕ} {S : Finset ℕ} :
    y ∈ upperTargets B S ↔ y ∈ S ∧ 3*B < 4*y ∧ y%3 ≠ 0 := by
  simp only [upperTargets, Finset.mem_filter, and_assoc]

/-- A uniform family of floor(h/2) legal indices per admissible target. -/
def selectedIndex (y i : ℕ) : ℕ := if y%3 = 1 then 2*i+1 else 2*i+2

private theorem two_pow_even_mod_three (i : ℕ) : (2^(2*i))%3 = 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+2 by omega, pow_add, Nat.mul_mod, ih]
    norm_num

private theorem two_pow_odd_mod_three (i : ℕ) : (2^(2*i+1))%3 = 2 := by
  rw [pow_succ, Nat.mul_mod, two_pow_even_mod_three]

theorem selectedIndex_bounds {h y i : ℕ} (hi : i < h/2) :
    1 ≤ selectedIndex y i ∧ selectedIndex y i ≤ h+1 := by
  unfold selectedIndex
  split_ifs <;> omega

theorem selectedIndex_congruence (y i : ℕ) (hy : y%3 ≠ 0) :
    (2^(selectedIndex y i+1)*y)%3 = 1 := by
  by_cases h1 : y%3 = 1
  · simp only [selectedIndex, if_pos h1]
    rw [show 2*i+1+1 = 2*(i+1) by omega, Nat.mul_mod,
      two_pow_even_mod_three, h1]
  · have h2 : y%3 = 2 := by omega
    simp only [selectedIndex, if_neg h1]
    rw [show 2*i+2+1 = 2*(i+1)+1 by omega, Nat.mul_mod,
      two_pow_odd_mod_three, h2]

theorem selectedIndex_injective (y : ℕ) : Function.Injective (selectedIndex y) := by
  intro i q he
  unfold selectedIndex at he
  split_ifs at he <;> omega

noncomputable def earlySources (L M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (earlySource L M)

noncomputable def selectedSources (L M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((upperTargets (2^L) S).product (Finset.range ((M-L)/2))).image
    (fun p => oneOddSource (M-L) p.1 (selectedIndex p.1 p.2))

theorem selectedSource_first {L M y i : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L))
    (hy : y ∈ upperTargets (2^L) S) (hi : i < (M-L)/2) :
    FirstEntry (dyadicCohort M) (2^L) (M-L+2)
      (oneOddSource (M-L) y (selectedIndex y i)) y := by
  obtain ⟨hyS, hyband, hymod⟩ := mem_upperTargets.mp hy
  exact oneOddSource_first L M y (selectedIndex y i) hL hM
    ⟨hyband, (mem_targets.mp (hS hyS)).2⟩
    (selectedIndex_bounds hi) (selectedIndex_congruence y i hymod)

theorem earlySources_card {L M : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L)) :
    (earlySources L M S).card = S.card := by
  unfold earlySources
  apply Finset.card_image_of_injOn
  intro y hy z hz he
  have hf := earlySource_first L M y hL hM (hS hy)
  have hg := earlySource_first L M z hL hM (hS hz)
  rw [he] at hf
  exact (firstEntry_unique hf hg).2

theorem selectedSources_card {L M : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L)) :
    (selectedSources L M S).card = ((M-L)/2)*(upperTargets (2^L) S).card := by
  have hinj : Set.InjOn
      (fun p : ℕ × ℕ => oneOddSource (M-L) p.1 (selectedIndex p.1 p.2))
      ((upperTargets (2^L) S).product (Finset.range ((M-L)/2))) := by
    intro p hp q hq he
    obtain ⟨hpY, hpI⟩ := Finset.mem_product.mp hp
    obtain ⟨hqY, hqI⟩ := Finset.mem_product.mp hq
    obtain ⟨hpS, hpBand, hpMod⟩ := mem_upperTargets.mp hpY
    obtain ⟨hqS, hqBand, hqMod⟩ := mem_upperTargets.mp hqY
    have hin := oneOddSource_injective L M p.1 (selectedIndex p.1 p.2)
      q.1 (selectedIndex q.1 q.2) hL hM
      ⟨hpBand, (mem_targets.mp (hS hpS)).2⟩
      ⟨hqBand, (mem_targets.mp (hS hqS)).2⟩
      (selectedIndex_bounds (Finset.mem_range.mp hpI))
      (selectedIndex_bounds (Finset.mem_range.mp hqI))
      (selectedIndex_congruence p.1 p.2 hpMod)
      (selectedIndex_congruence q.1 q.2 hqMod) he
    apply Prod.ext hin.1
    apply selectedIndex_injective q.1
    simpa only [hin.1] using hin.2
  unfold selectedSources
  rw [Finset.card_image_of_injOn hinj]
  simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range]
    using Nat.mul_comm (upperTargets (2^L) S).card ((M-L)/2)

theorem early_selected_disjoint {L M : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L)) :
    Disjoint (earlySources L M S) (selectedSources L M S) := by
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨y, hy, hyN⟩ := Finset.mem_image.mp hn
  obtain ⟨p, hp, hpN⟩ := Finset.mem_image.mp hm
  obtain ⟨hpY, hpI⟩ := Finset.mem_product.mp hp
  have hf := earlySource_first L M y hL hM (hS hy)
  have hg := selectedSource_first hL hM hS hpY (Finset.mem_range.mp hpI)
  rw [hyN] at hf
  rw [hpN] at hg
  have ht := (firstEntry_unique hf hg).1
  unfold earlyTime at ht
  split_ifs at ht <;> omega

theorem earlySources_subset_certified {L M : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L)) :
    earlySources L M S ⊆ certifiedOriginals (dyadicCohort M) (2^L) (8*M) S := by
  intro n hn
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
  apply firstEntry_mem_certifiedOriginals
    (he := earlySource_first L M y hL hM (hS hy)) (hy := hy)
  · unfold earlyTime
    split_ifs <;> omega
  · unfold earlyTime
    split_ifs <;> omega

theorem selectedSources_subset_certified {L M : ℕ} {S : Finset ℕ}
    (hL : 2 ≤ L) (hM : L+4 ≤ M) (hS : S ⊆ targets (2^L)) :
    selectedSources L M S ⊆ certifiedOriginals (dyadicCohort M) (2^L) (8*M) S := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hpY, hpI⟩ := Finset.mem_product.mp hp
  exact firstEntry_mem_certifiedOriginals (by omega) (by omega)
    (selectedSource_first hL hM hS hpY (Finset.mem_range.mp hpI))
    (mem_upperTargets.mp hpY).1

/-- Physical, distinct originals in I; no multiplicity premise is assumed. -/
theorem occupation_lower_bound (L M : ℕ) (hL : 2 ≤ L) (hM : L+4 ≤ M)
    (S : Finset ℕ) (hS : S ⊆ targets (2^L)) :
    S.card + ((M-L)/2)*(upperTargets (2^L) S).card ≤
      A_H (dyadicCohort M) (2^L) (8*M) S := by
  calc
    _ = (earlySources L M S ∪ selectedSources L M S).card := by
      rw [Finset.card_union_of_disjoint (early_selected_disjoint hL hM hS),
        earlySources_card hL hM hS, selectedSources_card hL hM hS]
    _ ≤ (certifiedOriginals (dyadicCohort M) (2^L) (8*M) S).card := by
      apply Finset.card_le_card
      intro n hn
      rcases Finset.mem_union.mp hn with he | ho
      · exact earlySources_subset_certified hL hM hS he
      · exact selectedSources_subset_certified hL hM hS ho
    _ = _ := certifiedOriginals_card _ _ _ _
      (by
        have hp : 0 < 2^L := by positivity
        omega)

/-- The complement includes every first-entry timeout, exactly as in R20. -/
theorem badOriginals_upper_bound (L M : ℕ) (hL : 2 ≤ L) (hM : L+4 ≤ M)
    (S : Finset ℕ) (hS : S ⊆ targets (2^L)) :
    (badOriginals (dyadicCohort M) (2^L) (8*M) S).card ≤
      2^M - (S.card + ((M-L)/2)*(upperTargets (2^L) S).card) := by
  have hc := bad_plus_certified_mass (dyadicCohort M) (2^L) (8*M)
    (by
      have hp : 0 < 2^L := by positivity
      omega)
    (fun n hn => dyadic_cohort_above (by omega) hn) S
  rw [dyadic_cohort_card] at hc
  change (badOriginals (dyadicCohort M) (2^L) (8*M) S).card +
    A_H (dyadicCohort M) (2^L) (8*M) S = 2^M at hc
  have hl := occupation_lower_bound L M hL hM S hS
  omega

/-- Every original keeps its own complete ratio and additive cost. -/
theorem firstEntry_original_ledger {I : Finset ℕ} {B t n y : ℕ}
    (he : FirstEntry I B t n y) :
    CollatzShortcut.g n t*(y : ℚ) = (n : ℚ)+CollatzShortcut.cost n t :=
  firstEntry_history he

/-- Compose a real certified arrival with its actual bounded suffix.
The bound is H+R, because H is the first-entry clock. -/
theorem certifiedOriginals_bounded_suffix {I S : Finset ℕ} {B H R n : ℕ}
    (hS : ∀ y ∈ S, ∃ r ≤ R, Collatz.terras_iter r y = 1)
    (hn : n ∈ certifiedOriginals I B H S) :
    ∃ q ≤ H+R, Collatz.terras_iter q n = 1 := by
  obtain ⟨u, hu, hn⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨_ha, hy⟩ := Finset.mem_filter.mp hn
  obtain ⟨r, hr, he⟩ := hS _ hy
  refine ⟨u+1+r, by have := Finset.mem_range.mp hu; omega, ?_⟩
  rw [← Collatz.terras_iter_add]
  exact he

/-- Fixed catalogue with an actual witness of at most 8L Terras steps. -/
noncomputable def S_L (L : ℕ) : Finset ℕ := by
  classical
  exact (targets (2^L)).filter (fun y => ∃ r ≤ 8*L, Collatz.terras_iter r y = 1)

theorem mem_S_L {L y : ℕ} :
    y ∈ S_L L ↔ y ∈ targets (2^L) ∧
      ∃ r ≤ 8*L, Collatz.terras_iter r y = 1 := by
  classical
  simp only [S_L, Finset.mem_filter]

theorem S_L_subset_targets (L : ℕ) : S_L L ⊆ targets (2^L) := by
  intro y hy
  exact (mem_S_L.mp hy).1

theorem S_L_bounded_certificate {L y : ℕ} (hy : y ∈ S_L L) :
    ∃ r ≤ 8*L, Collatz.terras_iter r y = 1 := (mem_S_L.mp hy).2

theorem S_L_reaches_one {L y : ℕ} (hy : y ∈ S_L L) : Collatz.ReachesOne y := by
  obtain ⟨r, _hr, he⟩ := S_L_bounded_certificate hy
  exact ⟨r, he⟩

theorem pow_two_mem_S_L (L : ℕ) : 2^L ∈ S_L L := by
  have hB : 0 < 2^L := by positivity
  apply mem_S_L.mpr
  refine ⟨mem_targets.mpr ⟨by omega, by omega⟩, L, by omega, ?_⟩
  simpa only [Nat.mul_one] using halves_iter L 1

private theorem pow_two_mod_three_ne_zero (L : ℕ) : (2^L)%3 ≠ 0 := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    have hm : (2^L)%3 = 1 ∨ (2^L)%3 = 2 := by omega
    rw [pow_succ, Nat.mul_mod]
    rcases hm with hm | hm <;> norm_num [hm]

noncomputable def r_L (L : ℕ) : ℕ := (upperTargets (2^L) (S_L L)).card

theorem r_L_pos (L : ℕ) : 1 ≤ r_L L := by
  have hB : 0 < 2^L := by positivity
  have hm : 2^L ∈ upperTargets (2^L) (S_L L) :=
    mem_upperTargets.mpr ⟨pow_two_mem_S_L L, by omega, pow_two_mod_three_ne_zero L⟩
  have hc := Finset.card_pos.mpr ⟨2^L, hm⟩
  change 1 ≤ (upperTargets (2^L) (S_L L)).card
  omega

theorem extra_gain_ge_two (L M : ℕ) (hM : L+4 ≤ M) :
    2 ≤ ((M-L)/2)*r_L L := by
  have hd : 2 ≤ (M-L)/2 := by omega
  have hr := r_L_pos L
  nlinarith

theorem catalogue_occupation_lower_bound (L M : ℕ) (hL : 2 ≤ L)
    (hM : L+4 ≤ M) :
    (S_L L).card + ((M-L)/2)*r_L L ≤
      A_H (dyadicCohort M) (2^L) (8*M) (S_L L) :=
  occupation_lower_bound L M hL hM (S_L L) (S_L_subset_targets L)

theorem catalogue_badOriginals_upper_bound (L M : ℕ) (hL : 2 ≤ L)
    (hM : L+4 ≤ M) :
    (badOriginals (dyadicCohort M) (2^L) (8*M) (S_L L)).card ≤
      2^M - ((S_L L).card + ((M-L)/2)*r_L L) :=
  badOriginals_upper_bound L M hL hM (S_L L) (S_L_subset_targets L)

theorem catalogue_original_bounded_certificate {L M n : ℕ}
    (hn : n ∈ certifiedOriginals (dyadicCohort M) (2^L) (8*M) (S_L L)) :
    ∃ q ≤ 8*M+8*L, Collatz.terras_iter q n = 1 :=
  certifiedOriginals_bounded_suffix
    (fun _ hy => S_L_bounded_certificate hy) hn

end CollatzOccupation
