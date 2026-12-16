import DensityConvergenceBridge
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace CollatzDensityBridge.SingleOddCut

open DensityConsumer

set_option Elab.async false
set_option maxHeartbeats 850000

/-- Positive odd originals at most `X` omitted from the certified catalogue. -/
def oddMissing (C : Finset ℕ) (X : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 X).filter fun n => n % 2 = 1) \ C

/-- An ordinary Collatz certificate with its raw step bound. -/
def Within (H n : ℕ) : Prop :=
  ∃ t ≤ H, (collatzStep^[t]) n = 1

/-- One certified odd original supplies every admitted dyadic lift. -/
theorem within_powTwo_mul {H u : ℕ} (h : Within H u) (j : ℕ) :
    Within (H+j) (2^j*u) := by
  obtain ⟨t, ht, hhit⟩ := h
  refine ⟨t+j, Nat.add_le_add_right ht j, ?_⟩
  rw [Function.iterate_add_apply, ordinary_halving_block, hhit]

private theorem mem_defect_cover {C : Finset ℕ} {X H J n : ℕ}
    (hC : ∀ u ∈ C, Within H u) (hn : n ∈ Finset.Icc 1 X)
    (hbad : ¬ Within (H+J) n) :
    n ∈ ((Finset.range J).product (oddMissing C X)).image
        (fun p => 2^p.1*p.2) ∪
      (Finset.Icc 1 (X/2^J)).image (fun u => 2^J*u) := by
  obtain ⟨hpos, hcut⟩ := Finset.mem_Icc.mp hn
  let j := padicValNat 2 n
  have hdvd : 2^j ∣ n := pow_padicValNat_dvd
  by_cases hj : j < J
  · obtain ⟨u, he⟩ := hdvd
    have hodd : u % 2 = 1 := by
      by_contra ho
      have hu2 : 2 ∣ u := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      obtain ⟨v, hv⟩ := hu2
      have hnext : 2^(j+1) ∣ n := ⟨v, by rw [he,hv,pow_succ,Nat.mul_assoc]⟩
      exact pow_succ_padicValNat_not_dvd (by omega : n ≠ 0) hnext
    have hu : u ≤ X := by
      calc
        u = 1*u := (one_mul u).symm
        _ ≤ 2^j*u := Nat.mul_le_mul_right u (Nat.one_le_pow j 2 (by decide))
        _ = n := he.symm
        _ ≤ X := hcut
    have hnot : u ∉ C := by
      intro hc
      obtain ⟨t, ht, hhit⟩ := within_powTwo_mul (hC u hc) j
      exact hbad ⟨t, by omega, by rw [he]; exact hhit⟩
    have hm : u ∈ oddMissing C X := by
      simp [oddMissing, hodd, hnot, hu]
      omega
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(j,u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, hm⟩, he.symm⟩)
  · have hJ : J ≤ j := by omega
    have hd : 2^J ∣ n := (pow_dvd_pow 2 hJ).trans hdvd
    obtain ⟨u, he⟩ := hd
    have hup : 1 ≤ u := by
      by_contra hu
      have : u=0 := by omega
      simp [this] at he
      omega
    have hu : u ≤ X/2^J := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^J)).2
      rw [Nat.mul_comm, ← he]
      exact hcut
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_Icc.mpr ⟨hup,hu⟩, he.symm⟩)

/-- A single catalogue in `[1,X]` gives a bound in that same cut. The
multiples of `2^J` cost at most `X / 2^J`, and each earlier layer costs at
most the deficit of the original odd catalogue. -/
theorem one_cut_bound (C : Finset ℕ) (X H J : ℕ)
    (hC : ∀ u ∈ C, Within H u) :
    X ≤ positiveCount (Within (H+J)) (X+1) +
      J*(oddMissing C X).card + X/2^J := by
  classical
  let full := Finset.Icc 1 X
  let good := positiveSet (Within (H+J)) (X+1)
  have hsubset : good ⊆ full := by
    intro n hn
    have h : n < X+1 ∧ 0<n ∧ Within (H+J) n := by
      simpa [good,positiveSet] using hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcount : (full \ good).card + good.card = X := by
    rw [Finset.card_sdiff_add_card_eq_card hsubset]
    simp [full]
  have hcover : (full \ good) ⊆
      ((Finset.range J).product (oddMissing C X)).image (fun p => 2^p.1*p.2) ∪
      (Finset.Icc 1 (X/2^J)).image (fun u => 2^J*u) := by
    intro n hn
    obtain ⟨hnfull, hngood⟩ := Finset.mem_sdiff.mp hn
    have hbad : ¬ Within (H+J) n := by
      intro hp
      apply hngood
      obtain ⟨hnpos, hnX⟩ := Finset.mem_Icc.mp hnfull
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hp⟩
    exact mem_defect_cover hC hnfull hbad
  have countBad : (full \ good).card ≤ J*(oddMissing C X).card + X/2^J := by
    calc
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ ((Finset.range J).product (oddMissing C X)).card +
          (Finset.Icc 1 (X/2^J)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by simp
  change X ≤ good.card + J*(oddMissing C X).card + X/2^J
  omega

/-- At arbitrarily large individual cuts the odd catalogue accounts for all
but an arbitrarily small fraction of the ambient cut. -/
def HasSingleOddCuts : Prop :=
  ∀ η : ℝ, 0 < η → ∀ K : ℕ, ∃ (X H : ℕ) (C : Finset ℕ),
    K ≤ X ∧ 0 < X ∧
      (∀ u ∈ C, 0 < u ∧ u ≤ X ∧ u % 2 = 1 ∧ Within H u) ∧
      ((oddMissing C X).card : ℝ) ≤ η*X

/-- Restriction of the same catalogue to each layer suffices for upper
natural density one, if the single-cut producer is supplied. -/
theorem upperOne_of_single_odd_cuts (producer : HasSingleOddCuts) :
    UpperCountDensityOne OrdinaryConverges := by
  intro ε hε K
  obtain ⟨J, hJ⟩ := exists_nat_gt (4/ε)
  have hJpos : (0:ℝ) < J := (div_pos (by norm_num) hε).trans hJ
  let η := ε/(4*(J:ℝ))
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨X,H,C,hK,hX,hC,hdef⟩ := producer η hη (max K J)
  have hJX : J ≤ X := (le_max_right K J).trans hK
  have hlarge : 4 < ε*(X:ℝ) := by
    have h : (4/ε:ℝ) < X := hJ.trans_le (by exact_mod_cast hJX)
    simpa [mul_comm] using (div_lt_iff₀ hε).mp h
  have hpow : 4 < ε*(2:ℝ)^J := by
    have hJR : (J:ℝ)<(2:ℝ)^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J))
    have h := hJ.trans hJR
    simpa [mul_comm] using (div_lt_iff₀ hε).mp h
  have hcharge : (J:ℝ)*((oddMissing C X).card:ℝ) ≤ ε*(X:ℝ)/4 := by
    calc
      _ ≤ (J:ℝ)*(η*X) := mul_le_mul_of_nonneg_left hdef hJpos.le
      _ = _ := by
        dsimp [η]
        field_simp [ne_of_gt hJpos]
        ring
  have hfloor : ((X/2^J : ℕ):ℝ)*(2:ℝ)^J ≤ X := by
    exact_mod_cast Nat.div_mul_le_self X (2^J)
  have htail : ((X/2^J : ℕ):ℝ) ≤ ε*(X:ℝ)/4 := by
    have hb : (0:ℝ) ≤ ((X/2^J : ℕ):ℝ) := by positivity
    have ht : 4*((X/2^J : ℕ):ℝ) ≤ ε*(X:ℝ) := calc
      _ ≤ ε*(((X/2^J : ℕ):ℝ)*(2:ℝ)^J) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hpow.le hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hfloor hε.le
    linarith
  have hfinite := one_cut_bound C X H J (fun u hu => (hC u hu).2.2.2)
  have hcount : (X:ℝ) ≤ (positiveCount (Within (H+J)) (X+1):ℝ) +
      (J:ℝ)*((oddMissing C X).card:ℝ) + ((X/2^J : ℕ):ℝ) := by
    exact_mod_cast hfinite
  have hgood : (positiveCount (Within (H+J)) (X+1):ℝ) ≤
      (positiveCount OrdinaryConverges (X+1):ℝ) := by
    exact_mod_cast (positiveCount_mono (Q := OrdinaryConverges) (P := Within (H+J))
      (fun _ _ ⟨t,_,ht⟩ => ⟨t,ht⟩) (X+1))
  refine ⟨X+1, by omega, by omega, ?_⟩
  push_cast
  nlinarith

theorem universal_of_predecessor_density_and_single_odd_cuts
    (predecessors : FixedTargetPositiveDensity) (producer : HasSingleOddCuts) :
    ∀ n : ℕ, 0<n → OrdinaryConverges n :=
  universal_of_predecessor_density_and_upper_one predecessors
    (upperOne_of_single_odd_cuts producer)

end CollatzDensityBridge.SingleOddCut
