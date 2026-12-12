import DensityConsumer.Density
import Common
import AncestralBudgetBridge

/-! The elementary density bridge uses ORDINARY Collatz on all positives.
The fixed-target density input is an explicit theorem argument, not an axiom
and not imported as if Mazur's analytic release had been replayed here.
Our older cubic consumer is linked only under its two visible inputs. -/
set_option Elab.async false
namespace CollatzDensityBridge
open DensityConsumer

noncomputable def positiveSet (P : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range X).filter fun n => 0<n ∧ P n

noncomputable def positiveCount (P : ℕ → Prop) (X : ℕ) : ℕ :=
  (positiveSet P X).card

def PositiveLowerCount (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ,0<c ∧ ∃ X0 : ℕ,∀ X : ℕ,X0≤X → c*X≤(positiveCount P X:ℝ)

def UpperCountDensityOne (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ,0<ε → ∀ K : ℕ,∃ X : ℕ,K≤X ∧ 0<X ∧
    (1-ε)*X≤(positiveCount P X:ℝ)

def OrdinaryConverges (n : ℕ) : Prop := Reaches n 1

def FixedTargetPositiveDensity : Prop :=
  ∀ a : ℕ,0<a → ¬3∣a → PositiveLowerCount (fun n => Reaches n a)

theorem positiveCount_mono {P Q : ℕ → Prop}
    (h : ∀ n : ℕ,0<n → P n → Q n) (X : ℕ) :
    positiveCount P X≤positiveCount Q X := by
  classical
  unfold positiveCount
  apply Finset.card_le_card
  intro n hn
  simp only [positiveSet,Finset.mem_filter,Finset.mem_range] at hn ⊢
  exact ⟨hn.1,hn.2.1,h n hn.2.1 hn.2.2⟩

theorem positiveCount_good_bad_le (P : ℕ → Prop) (X : ℕ) :
    positiveCount P X+positiveCount (fun n => ¬P n) X≤X := by
  classical
  let G := positiveSet P X
  let B := positiveSet (fun n => ¬P n) X
  have hd : Disjoint G B := by
    apply Finset.disjoint_left.mpr
    intro n hg hb
    simp only [G,B,positiveSet,Finset.mem_filter] at hg hb
    exact hb.2.2 hg.2.2
  have hs : G∪B⊆Finset.range X := by
    intro n hn
    rcases Finset.mem_union.mp hn with hg | hb
    · have hg' : n∈(Finset.range X).filter (fun n => 0<n ∧ P n) := by simpa [G,positiveSet] using hg
      exact (Finset.mem_filter.mp hg').1
    · have hb' : n∈(Finset.range X).filter (fun n => 0<n ∧ ¬P n) := by simpa [B,positiveSet] using hb
      exact (Finset.mem_filter.mp hb').1
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd,Finset.card_range] at hc
  change G.card+B.card≤X
  exact hc

/-- The known 1→4→2→1 cycle makes reaching1 forward invariant too. -/
theorem ordinary_converges_next {n : ℕ} (h : OrdinaryConverges n) :
    OrdinaryConverges (collatzStep n) := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero =>
    have hn : n=1 := by simpa using hk
    subst n
    refine ⟨2,?_⟩
    norm_num [Function.iterate_succ_apply,collatzStep]
  | succ k =>
    refine ⟨k,?_⟩
    simpa only [Function.iterate_succ_apply] using hk

theorem ordinary_converges_iterate {n : ℕ} (h : OrdinaryConverges n) (k : ℕ) :
    OrdinaryConverges ((collatzStep^[k]) n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using ordinary_converges_next ih

theorem ordinary_converges_forward {n a : ℕ}
    (h : OrdinaryConverges n) (ha : Reaches n a) : OrdinaryConverges a := by
  obtain ⟨k,hk⟩ := ha
  rw [←hk]
  exact ordinary_converges_iterate h k

/-- Every positive ordinary orbit reaches an eligible target. Such a target
may be even, as allowed by the external fixed-target theorem. -/
theorem ordinary_reaches_coprime_target (n : ℕ) : 0<n →
    ∃ a : ℕ,0<a ∧ ¬3∣a ∧ Reaches n a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n%2=0
    · have hp : 0<n/2 := by omega
      have hl : n/2<n := by omega
      obtain ⟨a,ha,ha3,hreach⟩ := ih (n/2) hl hp
      refine ⟨a,ha,ha3,reaches_trans ?_ hreach⟩
      refine ⟨1,?_⟩
      simp [collatzStep,he]
    · refine ⟨3*n+1,by omega,?_,?_⟩
      · intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      · refine ⟨1,?_⟩
        simp [collatzStep,he]

/-- ELEMENTARY amplification, conditional on the full fixed-target density
input. It concerns failure to reach1, not local descent relative to a seed. -/
theorem nonconvergence_positive_lower_count
    (hpred : FixedTargetPositiveDensity) {n : ℕ} (hn : 0<n)
    (hbad : ¬OrdinaryConverges n) :
    PositiveLowerCount (fun x => ¬OrdinaryConverges x) := by
  obtain ⟨a,ha,ha3,hna⟩ := ordinary_reaches_coprime_target n hn
  have hbadA : ¬OrdinaryConverges a := by
    intro hgood
    exact hbad (reaches_trans hna hgood)
  obtain ⟨c,hc,X0,hcount⟩ := hpred a ha ha3
  refine ⟨c,hc,X0,?_⟩
  intro X hX
  have hsub : positiveCount (fun x => Reaches x a) X≤
      positiveCount (fun x => ¬OrdinaryConverges x) X := by
    apply positiveCount_mono
    intro x _hx hxa hxgood
    exact hbadA (ordinary_converges_forward hxgood hxa)
  have hsubR : (positiveCount (fun x => Reaches x a) X:ℝ)≤
      positiveCount (fun x => ¬OrdinaryConverges x) X := by exact_mod_cast hsub
  exact (hcount X hX).trans hsubR

/-- The statistical-to-pointwise bridge: BOTH premises stay visible. -/
theorem universal_of_predecessor_density_and_upper_one
    (hpred : FixedTargetPositiveDensity)
    (hdense : UpperCountDensityOne OrdinaryConverges) :
    ∀ n : ℕ,0<n → OrdinaryConverges n := by
  intro n hn
  by_contra hbad
  obtain ⟨c,hc,X0,hbadCount⟩ := nonconvergence_positive_lower_count hpred hn hbad
  obtain ⟨X,hX0,hXp,hgoodCount⟩ := hdense (c/2) (by linarith) X0
  have hbadX := hbadCount X hX0
  have hpart := positiveCount_good_bad_le OrdinaryConverges X
  have hpartR : (positiveCount OrdinaryConverges X:ℝ)+
      positiveCount (fun x => ¬OrdinaryConverges x) X≤(X:ℝ) := by exact_mod_cast hpart
  have hXR : (0:ℝ)<X := by exact_mod_cast hXp
  nlinarith

/-- Recover the exact fixed-target interface from the EXISTING local cubic
consumer only under its unproved UniformMoment and SourceSupply inputs. -/
theorem fixed_target_density_of_consumer_inputs {F : ReferenceFamily} {A K : ℝ}
    (hA : 0<A) (hK : 0<K) (hm : UniformMoment F A) (hs : SourceSupply F K) :
    FixedTargetPositiveDensity := by
  intro a ha ha3
  obtain ⟨hc,Y0,_hY0,hcount⟩ := eventual_predecessor_count hA hK hm hs a ha ha3
  refine ⟨densityCoefficient A K/(a:ℝ)^3,by positivity,Y0,?_⟩
  intro X hX
  have he : positiveCount (fun n => Reaches n a) X=(predecessorsBelow a X).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro n
    simp only [positiveSet,predecessorsBelow,Finset.mem_filter,Finset.mem_range]
  rw [he]
  exact hcount X hX

/-- Conditional composition with the project's older consumer. None of the
three load-bearing inputs is silently discharged by this theorem. -/
theorem universal_of_consumer_inputs_and_upper_one {F : ReferenceFamily} {A K : ℝ}
    (hA : 0<A) (hK : 0<K) (hm : UniformMoment F A) (hs : SourceSupply F K)
    (hdense : UpperCountDensityOne OrdinaryConverges) :
    ∀ n : ℕ,0<n → OrdinaryConverges n :=
  universal_of_predecessor_density_and_upper_one
    (fixed_target_density_of_consumer_inputs hA hK hm hs) hdense

/-- A block of ordinary halvings, with its clock explicit. -/
theorem ordinary_halving_block (k y : ℕ) :
    (collatzStep^[k]) (2^k*y)=y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hp : 2^(k+1)*y=2*(2^k*y) := by rw [pow_succ];ring
    have hs : collatzStep (2*(2^k*y))=2^k*y := by
      rw [collatzStep,if_pos (by omega)]
      omega
    rw [hp,hs]
    exact ih

/-- A certified accelerated return on an ODD input is an actual ordinary
path. It is not one ordinary step: it uses1+valuation ordinary steps. -/
theorem ordinary_reaches_accelerated_step {n : ℕ} (ho : n%2=1) :
    Reaches n (CollatzBandExit.step n) := by
  have hs : collatzStep n=3*n+1 := by
    simp [collatzStep,show n%2≠0 by omega]
  have hf := CollatzBandExit.step_factor n
  refine ⟨padicValNat 2 (3*n+1)+1,?_⟩
  rw [Function.iterate_add_apply]
  change (collatzStep^[padicValNat 2 (3*n+1)]) (collatzStep n)=CollatzBandExit.step n
  rw [hs]
  have hh := ordinary_halving_block (padicValNat 2 (3*n+1)) (CollatzBandExit.step n)
  rw [hf] at hh
  exact hh

theorem ordinary_reaches_accelerated_iterate {n : ℕ} (ho : n%2=1) (k : ℕ) :
    Reaches n (CollatzBandExit.orbit n k) := by
  induction k with
  | zero => exact ⟨0,by simp [CollatzBandExit.orbit_zero]⟩
  | succ k ih =>
    change Reaches n (CollatzBandExit.step (CollatzBandExit.orbit n k))
    exact reaches_trans ih
      (ordinary_reaches_accelerated_step (CollatzBandExit.orbit_odd ho k))

theorem accelerated_convergence_implies_ordinary {n : ℕ} (ho : n%2=1)
    (h : CollatzBandExit.reachesOne n) : OrdinaryConverges n := by
  obtain ⟨k,hk⟩ := h
  have hr := ordinary_reaches_accelerated_iterate ho k
  rw [hk] at hr
  exact hr

/-- A COMPLETE certificate contains actual accelerated reachability to1;
local descent or an unproved induction hypothesis cannot inhabit this type.
Halving prefixes allow the ordinary population of all positives. -/
def CompleteOddCertificate (n : ℕ) : Prop :=
  ∃ k y : ℕ,y%2=1 ∧ n=2^k*y ∧ CollatzBandExit.reachesOne y

theorem complete_certificate_sound {n : ℕ} (h : CompleteOddCertificate n) :
    OrdinaryConverges n := by
  obtain ⟨k,y,ho,hn,hy⟩ := h
  have hr : Reaches n y := by
    refine ⟨k,?_⟩
    rw [hn]
    exact ordinary_halving_block k y
  exact reaches_trans hr (accelerated_convergence_implies_ordinary ho hy)

theorem complete_certificate_count_le (X : ℕ) :
    positiveCount CompleteOddCertificate X≤positiveCount OrdinaryConverges X :=
  positiveCount_mono (fun _ _ h => complete_certificate_sound h) X

theorem upper_one_of_complete_certificates
    (hdense : UpperCountDensityOne CompleteOddCertificate) :
    UpperCountDensityOne OrdinaryConverges := by
  intro ε hε K
  obtain ⟨X,hK,hXp,hX⟩ := hdense ε hε K
  refine ⟨X,hK,hXp,hX.trans ?_⟩
  exact_mod_cast complete_certificate_count_le X

/-- A mathematically sound route from COMPLETE certificates to the Mazur
interface. Density1 of this certificate set remains an explicit open input. -/
theorem universal_of_target_density_and_complete_certificates
    (hpred : FixedTargetPositiveDensity)
    (hdense : UpperCountDensityOne CompleteOddCertificate) :
    ∀ n : ℕ,0<n → OrdinaryConverges n :=
  universal_of_predecessor_density_and_upper_one hpred
    (upper_one_of_complete_certificates hdense)

end CollatzDensityBridge
