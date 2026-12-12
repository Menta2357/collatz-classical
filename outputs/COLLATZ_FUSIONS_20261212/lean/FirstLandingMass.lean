import ShortcutHistory
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-! Exact finite first-landing multiplicities on ORIGINAL sources.
F is Collatz.terras, with shortcut clock t. No survivor normalization,
capacity relaxation, common fibre ratio or vanishing-mass premise is used.
The explicit target certificates below are true ReachesOne certificates.
Early dyadic occupation rows are not claimed by this module. -/
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open scoped BigOperators
namespace CollatzLanding

/-- Original sources that stayed strictly above B through every clock0..t. -/
noncomputable def live (I : Finset ℕ) (B : ℕ) : ℕ → Finset ℕ
  | 0 => I.filter (fun n => B<n)
  | t+1 => (live I B t).filter (fun n => B<Collatz.terras_iter (t+1) n)

/-- A fibre retains distinct ORIGINAL n even when several paths coalesce. -/
noncomputable def fibre (I : Finset ℕ) (B t x : ℕ) : Finset ℕ :=
  (live I B t).filter (fun n => Collatz.terras_iter t n=x)
noncomputable def mass (I : Finset ℕ) (B t x : ℕ) : ℕ := (fibre I B t x).card

/-- Row indexed by t consists of FIRST arrivals at shortcut time t+1. -/
noncomputable def arrivals (I : Finset ℕ) (B t : ℕ) : Finset ℕ :=
  (live I B t).filter (fun n => Collatz.terras_iter (t+1) n≤B)
noncomputable def landingFibre (I : Finset ℕ) (B t y : ℕ) : Finset ℕ :=
  (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n=y)
noncomputable def landingCount (I : Finset ℕ) (B t y : ℕ) : ℕ :=
  (landingFibre I B t y).card
noncomputable def targets (B : ℕ) : Finset ℕ :=
  (Finset.range (B+1)).filter (fun y => B/2<y)

/-- Timeouts plus first arrivals outside the supplied certificate set. -/
noncomputable def badOriginals (I : Finset ℕ) (B H : ℕ) (S : Finset ℕ) : Finset ℕ :=
  live I B H ∪ (Finset.range H).biUnion
    (fun t => (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∉S))
noncomputable def dyadicCohort (M : ℕ) : Finset ℕ := Finset.Ico (2^M) (2^(M+1))

theorem mem_live_iff {I : Finset ℕ} {B t n : ℕ} :
    n∈live I B t ↔ n∈I ∧ ∀ i : ℕ, i≤t → B<Collatz.terras_iter i n := by
  induction t with
  | zero => simp [live,Collatz.terras_iter]
  | succ t ih =>
    change n∈(live I B t).filter (fun n => B<Collatz.terras_iter (t+1) n) ↔ _
    rw [Finset.mem_filter,ih]
    constructor
    · rintro ⟨⟨hn,hs⟩,ht⟩
      refine ⟨hn,?_⟩
      intro i hi
      by_cases he : i=t+1
      · simpa only [he] using ht
      · exact hs i (by omega)
    · rintro ⟨hn,hs⟩
      exact ⟨⟨hn,fun i hi => hs i (by omega)⟩,hs (t+1) (by omega)⟩

theorem mem_live_succ {I : Finset ℕ} {B t n : ℕ} :
    n∈live I B (t+1) ↔ n∈live I B t ∧ B<Collatz.terras_iter (t+1) n := by
  exact Finset.mem_filter

theorem live_zero {I : Finset ℕ} {B : ℕ} (hI : ∀ n∈I, B<n) : live I B 0=I := by
  exact Finset.filter_true_of_mem hI

theorem live_current_above {I : Finset ℕ} {B t n : ℕ} (hn : n∈live I B t) :
    B<Collatz.terras_iter t n := (mem_live_iff.mp hn).2 t (by omega)

theorem mass_zero_below {I : Finset ℕ} {B t x : ℕ} (hx : x≤B) : mass I B t x=0 := by
  have he : fibre I B t x=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hn
    have := live_current_above hl
    omega
  unfold mass
  rw [he]
  rfl

private theorem even_preimage (x : ℕ) : Collatz.terras (2*x)=x := by
  have hf := Collatz.two_mul_terras_even (2*x) (by omega)
  omega

private theorem odd_preimage {x : ℕ} (hx : x%3=2) :
    Collatz.terras ((2*x-1)/3)=x := by
  have hd := Nat.mod_add_div (2*x-1) 3
  have hf : 3*((2*x-1)/3)+1=2*x ∧ ((2*x-1)/3)%2=1 := by omega
  have ht := Collatz.two_mul_terras_odd ((2*x-1)/3) hf.2
  omega

private theorem preimages {a x : ℕ} :
    Collatz.terras a=x ↔ a=2*x ∨ (x%3=2 ∧ a=(2*x-1)/3) := by
  constructor
  · intro hf
    rcases Nat.mod_two_eq_zero_or_one a with he|ho
    · have ht := Collatz.two_mul_terras_even a he
      rw [hf] at ht
      exact Or.inl (by omega)
    · have ht := Collatz.two_mul_terras_odd a ho
      rw [hf] at ht
      exact Or.inr ⟨by omega,by omega⟩
  · rintro (he|⟨hx,ha⟩)
    · rw [he]; exact even_preimage x
    · rw [ha]; exact odd_preimage hx

private theorem fibres_disjoint {I : Finset ℕ} {B t x y : ℕ} (hxy : x≠y) :
    Disjoint (fibre I B t x) (fibre I B t y) := by
  apply Finset.disjoint_left.mpr
  intro n hx hy
  exact hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

private theorem fibre_step_set (I : Finset ℕ) (B t x : ℕ) (hx : B<x) :
    fibre I B (t+1) x=fibre I B t (2*x) ∪
      (if x%3=2 ∧ B<(2*x-1)/3 then fibre I B t ((2*x-1)/3) else ∅) := by
  ext n
  simp only [fibre,Finset.mem_filter,mem_live_succ,Finset.mem_union]
  by_cases hc : x%3=2 ∧ B<(2*x-1)/3
  · rw [if_pos hc]
    simp only [fibre,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩
      rw [Collatz.terras_iter_succ'] at he
      rcases preimages.mp he with hEven|⟨_hm,hOdd⟩
      · exact Or.inl ⟨hl,hEven⟩
      · exact Or.inr ⟨hl,hOdd⟩
    · rintro (⟨hl,he⟩|⟨hl,ho⟩)
      · have hn : Collatz.terras_iter (t+1) n=x := by
          rw [Collatz.terras_iter_succ',he,even_preimage]
        exact ⟨⟨hl,by rw [hn]; exact hx⟩,hn⟩
      · have hn : Collatz.terras_iter (t+1) n=x := by
          rw [Collatz.terras_iter_succ',ho,odd_preimage hc.1]
        exact ⟨⟨hl,by rw [hn]; exact hx⟩,hn⟩
  · rw [if_neg hc]
    simp only [Finset.notMem_empty,or_false]
    constructor
    · rintro ⟨⟨hl,_⟩,he⟩
      rw [Collatz.terras_iter_succ'] at he
      rcases preimages.mp he with hEven|⟨hm,hOdd⟩
      · exact ⟨hl,hEven⟩
      · have ha := live_current_above hl
        exact False.elim (hc ⟨hm,by omega⟩)
    · rintro ⟨hl,he⟩
      have hn : Collatz.terras_iter (t+1) n=x := by
        rw [Collatz.terras_iter_succ',he,even_preimage]
      exact ⟨⟨hl,by rw [hn]; exact hx⟩,hn⟩

/-- Exact original-multiplicity operator ONLY on x>B. -/
theorem mass_step (I : Finset ℕ) (B t x : ℕ) (hx : B<x) :
    mass I B (t+1) x=mass I B t (2*x)+
      if x%3=2 ∧ B<(2*x-1)/3 then mass I B t ((2*x-1)/3) else 0 := by
  have hd : Disjoint (fibre I B t (2*x))
      (if x%3=2 ∧ B<(2*x-1)/3 then fibre I B t ((2*x-1)/3) else ∅) := by
    by_cases hc : x%3=2 ∧ B<(2*x-1)/3
    · rw [if_pos hc]
      apply fibres_disjoint
      omega
    · rw [if_neg hc]
      exact Finset.disjoint_empty_right _
  unfold mass
  rw [fibre_step_set I B t x hx,Finset.card_union_of_disjoint hd]
  by_cases hc : x%3=2 ∧ B<(2*x-1)/3 <;> simp [hc]

theorem mem_targets {B y : ℕ} : y∈targets B ↔ B/2<y ∧ y≤B := by
  simp only [targets,Finset.mem_filter,Finset.mem_range]
  omega

private theorem even_first_crossing {a y B : ℕ} (_hB : 1≤B)
    (ha : B<a) (hf : Collatz.terras a=y) (hy : y≤B) :
    a=2*y ∧ B/2<y := by
  rcases Nat.mod_two_eq_zero_or_one a with he|ho
  · have ht := Collatz.two_mul_terras_even a he
    rw [hf] at ht
    omega
  · have ht := Collatz.two_mul_terras_odd a ho
    rw [hf] at ht
    omega

/-- All first crossings are real even arrivals in the band(B/2,B]. -/
theorem arrival_support {I : Finset ℕ} {B t n : ℕ} (hB : 1≤B)
    (hn : n∈arrivals I B t) : Collatz.terras_iter (t+1) n∈targets B := by
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hn
  have ha := live_current_above hl
  have hf : Collatz.terras (Collatz.terras_iter t n)=Collatz.terras_iter (t+1) n :=
    (Collatz.terras_iter_succ' t n).symm
  exact mem_targets.mpr ⟨(even_first_crossing hB ha hf he).2,he⟩

theorem landing_fibre_eq {I : Finset ℕ} {B t y : ℕ} (hB : 1≤B)
    (hy : y∈targets B) : landingFibre I B t y=fibre I B t (2*y) := by
  ext n
  simp only [landingFibre,arrivals,fibre,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hl,hbound⟩,he⟩
    have hf : Collatz.terras (Collatz.terras_iter t n)=y := by
      rw [←Collatz.terras_iter_succ']; exact he
    exact ⟨hl,(even_first_crossing hB (live_current_above hl) hf (by omega)).1⟩
  · rintro ⟨hl,he⟩
    have hn : Collatz.terras_iter (t+1) n=y := by
      rw [Collatz.terras_iter_succ',he,even_preimage]
    exact ⟨⟨hl,by rw [hn]; exact (mem_targets.mp hy).2⟩,hn⟩

theorem landing_count_eq {I : Finset ℕ} {B t y : ℕ} (hB : 1≤B)
    (hy : y∈targets B) : landingCount I B t y=mass I B t (2*y) := by
  unfold landingCount mass
  rw [landing_fibre_eq hB hy]

/-- Exact mass on ANY supplied finite target subset; no certificate premise
is needed to count it, and no iid or survivor-law premise is present. -/
theorem row_sum_targets (I : Finset ℕ) (B t : ℕ) (hB : 1≤B) (S : Finset ℕ) :
    (∑ y∈S∩targets B, mass I B t (2*y))=
      ((arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∈S)).card := by
  have hs := Finset.sum_card_fiberwise_eq_card_filter
    (arrivals I B t) (S∩targets B) (fun n => Collatz.terras_iter (t+1) n)
  have he : (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∈S∩targets B)=
      (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∈S) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_inter]
    constructor
    · rintro ⟨hn,hS,_hJ⟩; exact ⟨hn,hS⟩
    · rintro ⟨hn,hS⟩; exact ⟨hn,hS,arrival_support hB hn⟩
  rw [he] at hs
  calc
    _ = ∑ y∈S∩targets B, (landingFibre I B t y).card := by
      apply Finset.sum_congr rfl
      intro y hy
      exact congrArg Finset.card (landing_fibre_eq hB (Finset.mem_inter.mp hy).2).symm
    _ = _ := hs

theorem arrival_card (I : Finset ℕ) (B t : ℕ) (hB : 1≤B) :
    (arrivals I B t).card=∑ y∈targets B, mass I B t (2*y) := by
  have hs := row_sum_targets I B t hB (targets B)
  simp only [Finset.inter_self] at hs
  have he : (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∈targets B)=
      arrivals I B t := Finset.filter_true_of_mem (fun _ hn => arrival_support hB hn)
  rw [he] at hs
  exact hs.symm

private theorem live_arrival_partition (I : Finset ℕ) (B t : ℕ) :
    (live I B (t+1)).card+(arrivals I B t).card=(live I B t).card := by
  have hs := Finset.filter_card_add_filter_neg_card_eq_card
    (s:=live I B t) (fun n => B<Collatz.terras_iter (t+1) n)
  change ((live I B t).filter (fun n => B<Collatz.terras_iter (t+1) n)).card+
    ((live I B t).filter (fun n => Collatz.terras_iter (t+1) n≤B)).card=_
  simpa only [not_lt] using hs

private theorem conservation_arrivals (I : Finset ℕ) (B H : ℕ)
    (hI : ∀ n∈I, B<n) :
    (live I B H).card+(∑ t∈Finset.range H,(arrivals I B t).card)=I.card := by
  induction H with
  | zero => simp only [Finset.sum_range_zero,Nat.add_zero]; rw [live_zero hI]
  | succ H ih =>
    rw [Finset.sum_range_succ]
    have hs := live_arrival_partition I B H
    omega

/-- Exact conservation of ORIGINAL cohort mass for every finite horizon. -/
theorem finite_conservation (I : Finset ℕ) (B H : ℕ) (hB : 1≤B)
    (hI : ∀ n∈I, B<n) :
    (live I B H).card+(∑ t∈Finset.range H, ∑ y∈targets B,mass I B t (2*y))=I.card := by
  have hc := conservation_arrivals I B H hI
  have hs : (∑ t∈Finset.range H, ∑ y∈targets B,mass I B t (2*y))=
      ∑ t∈Finset.range H,(arrivals I B t).card := by
    apply Finset.sum_congr rfl
    intro t _ht
    exact (arrival_card I B t hB).symm
  rw [hs]
  exact hc

private theorem arrival_time_disjoint {I : Finset ℕ} {B s t : ℕ} (hst : s≠t) :
    Disjoint (arrivals I B s) (arrivals I B t) := by
  apply Finset.disjoint_left.mpr
  intro n hs ht
  obtain ⟨hls,hends⟩ := Finset.mem_filter.mp hs
  obtain ⟨hlt,hendt⟩ := Finset.mem_filter.mp ht
  have hss := (mem_live_iff.mp hls).2
  have htt := (mem_live_iff.mp hlt).2
  rcases lt_or_gt_of_ne hst with hst|hts
  · have := htt (s+1) (by omega); omega
  · have := hss (t+1) (by omega); omega

private theorem live_disjoint_arrival {I : Finset ℕ} {B H t : ℕ} (ht : t<H) :
    Disjoint (live I B H) (arrivals I B t) := by
  apply Finset.disjoint_left.mpr
  intro n hl ha
  obtain ⟨_hprev,hend⟩ := Finset.mem_filter.mp ha
  have := (mem_live_iff.mp hl).2 (t+1) (by omega)
  omega

private theorem bad_card (I : Finset ℕ) (B H : ℕ) (S : Finset ℕ) :
    (badOriginals I B H S).card=(live I B H).card+
      ∑ t∈Finset.range H,((arrivals I B t).filter
        (fun n => Collatz.terras_iter (t+1) n∉S)).card := by
  have hd : Disjoint (live I B H) ((Finset.range H).biUnion
      (fun t => (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∉S))) := by
    apply Finset.disjoint_left.mpr
    intro n hl hb
    obtain ⟨t,ht,hn⟩ := Finset.mem_biUnion.mp hb
    exact (Finset.disjoint_left.mp (live_disjoint_arrival (Finset.mem_range.mp ht)))
      hl (Finset.mem_filter.mp hn).1
  have hp : (Finset.range H).toSet.PairwiseDisjoint
      (fun t => (arrivals I B t).filter (fun n => Collatz.terras_iter (t+1) n∉S)) := by
    intro s _hs t _ht hst
    apply Finset.disjoint_left.mpr
    intro n hs ht
    exact (Finset.disjoint_left.mp (arrival_time_disjoint hst))
      (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
  unfold badOriginals
  rw [Finset.card_union_of_disjoint hd,Finset.card_biUnion hp]

/-- Timeouts and first landings outside S are actual disjoint originals.
Their count plus the certified-target arrival mass equals the ORIGINAL I.card. -/
theorem bad_plus_certified_mass (I : Finset ℕ) (B H : ℕ) (hB : 1≤B)
    (hI : ∀ n∈I, B<n) (S : Finset ℕ) :
    (badOriginals I B H S).card+
      (∑ t∈Finset.range H,∑ y∈S∩targets B,mass I B t (2*y))=I.card := by
  have hc := conservation_arrivals I B H hI
  have hs : (∑ t∈Finset.range H,((arrivals I B t).filter
      (fun n => Collatz.terras_iter (t+1) n∉S)).card)+
      (∑ t∈Finset.range H,∑ y∈S∩targets B,mass I B t (2*y))=
      ∑ t∈Finset.range H,(arrivals I B t).card := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _ht
    rw [row_sum_targets I B t hB S]
    have hp := Finset.filter_card_add_filter_neg_card_eq_card
      (s:=arrivals I B t) (fun n => Collatz.terras_iter (t+1) n∈S)
    omega
  rw [bad_card I B H S]
  omega

/-- True arrival certificates on S transfer only along an ACTUAL first landing. -/
theorem certified_landing_reaches_one {I S : Finset ℕ} {B t n : ℕ}
    (hS : ∀ y∈S,Collatz.ReachesOne y)
    (_hn : n∈arrivals I B t) (hy : Collatz.terras_iter (t+1) n∈S) :
    Collatz.ReachesOne n := by
  exact (Collatz.ReachesOne.shift_iff n (t+1)).mp (hS _ hy)

private theorem original_partition {I : Finset ℕ} {B H n : ℕ}
    (hI : ∀ a∈I,B<a) (hn : n∈I) :
    n∈live I B H ∨ ∃ t<H,n∈arrivals I B t := by
  induction H with
  | zero => exact Or.inl (by rw [live_zero hI]; exact hn)
  | succ H ih =>
    rcases ih with hl|⟨t,ht,ha⟩
    · by_cases he : B<Collatz.terras_iter (H+1) n
      · exact Or.inl (mem_live_succ.mpr ⟨hl,he⟩)
      · exact Or.inr ⟨H,by omega,Finset.mem_filter.mpr ⟨hl,by omega⟩⟩
    · exact Or.inr ⟨t,by omega,ha⟩

/-- Actual nonconvergent originals remain in this finite bad set. This is
an inclusion, not a bound proving that the bad mass vanishes. -/
theorem nonconvergent_mem_bad {I S : Finset ℕ} {B H n : ℕ}
    (hI : ∀ a∈I,B<a) (hS : ∀ y∈S,Collatz.ReachesOne y)
    (hn : n∈I) (hbad : ¬Collatz.ReachesOne n) : n∈badOriginals I B H S := by
  rcases original_partition hI hn (H:=H) with hl|⟨t,ht,ha⟩
  · exact Finset.mem_union.mpr (Or.inl hl)
  · have he : Collatz.terras_iter (t+1) n∉S := by
      intro hy
      exact hbad (certified_landing_reaches_one hS ha hy)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_range.mpr ht,Finset.mem_filter.mpr ⟨ha,he⟩⟩))

/-- Each fibre member keeps its OWN history, even at a shared state x. -/
theorem fibre_original_history {I : Finset ℕ} {B t x n : ℕ} (hn : n∈fibre I B t x) :
    CollatzShortcut.g n t*(x:ℚ)=(n:ℚ)+CollatzShortcut.cost n t := by
  have hi := CollatzShortcut.weighted_identity n t
  rw [(Finset.mem_filter.mp hn).2] at hi
  exact hi

/-- A finite fibre sum retains every individual ratio and cost; no common
ratio across different original sources is assumed or factored out. -/
theorem fibre_ledger_sum (I : Finset ℕ) (B t x : ℕ) :
    (∑ n∈fibre I B t x,CollatzShortcut.g n t*(x:ℚ))=
      ∑ n∈fibre I B t x,((n:ℚ)+CollatzShortcut.cost n t) := by
  apply Finset.sum_congr rfl
  intro n hn
  exact fibre_original_history hn

theorem dyadic_cohort_card (M : ℕ) : (dyadicCohort M).card=2^M := by
  unfold dyadicCohort
  rw [Nat.card_Ico,pow_succ]
  omega

theorem dyadic_cohort_above {L M n : ℕ} (hLM : L<M) (hn : n∈dyadicCohort M) :
    2^L<n := by
  have hp : 2^L<2^M := Nat.pow_lt_pow_right (by norm_num) hLM
  have hi : 2^M≤n := (Finset.mem_Ico.mp hn).1
  omega

/-- Certified-target mass in the row indexed by t, arriving at time t+1. -/
noncomputable def certifiedRow (I : Finset ℕ) (B t : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ y∈S∩targets B, mass I B t (2*y)

/-- The exact two-row dual expression; no positive lower bound is asserted. -/
noncomputable def dualRow (I : Finset ℕ) (B t : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ y∈S∩targets B, (mass I B t (2*y)+mass I B t (4*y)+
    if y%3=1 ∧ B<(4*y-1)/3 then mass I B t ((4*y-1)/3) else 0)

/-- Apply the real mass operator to the live predecessor2y>B. -/
theorem dual_summand (I : Finset ℕ) (B t y : ℕ) (hy : y∈targets B) :
    mass I B t (2*y)+mass I B t (4*y)+
      (if y%3=1 ∧ B<(4*y-1)/3 then mass I B t ((4*y-1)/3) else 0)=
      mass I B t (2*y)+mass I B (t+1) (2*y) := by
  have hx : B<2*y := by have := (mem_targets.mp hy).1; omega
  have hm : (2*y)%3=2 ↔ y%3=1 := by omega
  have hs := mass_step I B t (2*y) hx
  rw [show 2*(2*y)=4*y by omega] at hs
  simp only [hm] at hs
  omega

/-- D_t counts exactly the two arrival rows at t+1 and t+2. -/
theorem dual_pair_identity (I : Finset ℕ) (B t : ℕ) (S : Finset ℕ) :
    dualRow I B t S=certifiedRow I B t S+certifiedRow I B (t+1) S := by
  unfold dualRow certifiedRow
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  exact dual_summand I B t y (Finset.mem_inter.mp hy).2

/-- Disjoint time pairs count arrivals1..2K exactly once; arbitrary
consecutive dual rows would overlap and are not summed by this identity. -/
theorem dual_pairs_horizon (I : Finset ℕ) (B K : ℕ) (S : Finset ℕ) :
    (∑ j∈Finset.range K,dualRow I B (2*j) S)=
      ∑ t∈Finset.range (2*K),certifiedRow I B t S := by
  induction K with
  | zero => simp only [Nat.mul_zero,Finset.sum_range_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ,ih,dual_pair_identity]
    rw [show 2*(K+1)=2*K+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    omega

end CollatzLanding
