import PhysicalOrderSchedule
import OrderBalanceAlgebra
import HalfReentryIntegration

set_option Elab.async false
namespace CollatzBandExit

/-- Availability of an ACTUAL half-source encounter, without assuming the
source smaller than the seed. r is its clock; s starts at the checkpoint. -/
def orderHalfAvailable (n M : ℕ) : Prop :=
  ∃ a r s : ℕ, 0<a ∧ a%2=1 ∧ 2*a+1=orderState n M ∧
    orbit a r=orbit (orderState n M) s

theorem order_half_available_of_1113 {n M : ℕ}
    (h0 : valuation n (orderTime n M)=1)
    (h1 : valuation n (orderTime n M+1)=1)
    (h2 : valuation n (orderTime n M+2)=1)
    (h3 : valuation n (orderTime n M+3)=3) : orderHalfAvailable n M := by
  have v0 : valuation (orderState n M) 0=1 := by simpa [orderState,valuation_shift] using h0
  have v1 : valuation (orderState n M) 1=1 := by simpa [orderState,valuation_shift] using h1
  have v2 : valuation (orderState n M) 2=1 := by simpa [orderState,valuation_shift] using h2
  have v3 : valuation (orderState n M) 3=3 := by simpa [orderState,valuation_shift] using h3
  obtain ⟨q,hq⟩ := lowBand_macro42_shape v0 v1 v2 v3
  refine ⟨64*q+39,4,4,by omega,by omega,?_,?_⟩
  · rw [hq];omega
  · rw [hq]
    exact (half1113_real_encounter q).1

/-- Balance forces height on this physical calendar; height is not a premise. -/
theorem order_balance_forces_height {n : ℕ} (hn : 7≤n) (ho : n%2=1) (M : ℕ)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M) :
    2*orderState n M≤3*n+1 := by
  have hp : orderProduct n M≤1 := order_balanced_product_le_one hbalance
  have hnq : (7:ℚ)≤n := by exact_mod_cast hn
  have hB : (0:ℚ)≤(15*(n:ℚ)-41)/2 := by linarith
  have hm := mul_le_mul_of_nonneg_right hp hB
  have he := order_physical_envelope ho M
  have hh : recoveryPotential (orderState n M)≤(15*(n:ℚ)-41)/2 := by
    simpa only [one_mul] using le_trans he hm
  unfold recoveryPotential at hh
  have hq : (2:ℚ)*orderState n M≤3*(n:ℚ)+1 := by linarith
  exact_mod_cast hq

theorem order_half_and_balance_yields_exit {n : ℕ} (hn : 7≤n) (ho : n%2=1) (M : ℕ)
    (hhalf : orderHalfAvailable n M)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M) : smallerSourceExit n := by
  obtain ⟨a,r,s,hpos,haodd,hsource,hmeet⟩ := hhalf
  have hheight := order_balance_forces_height hn ho M hbalance
  have hlt : a<n := by omega
  refine ⟨a,orderTime n M+s,r,hpos,haodd,hlt,?_⟩
  rw [orbit_shift]
  exact hmeet.symm

/-- Minimality is explicit and strictly stronger than merely no descent. -/
theorem minimal_failure_order_strict_balance {n : ℕ} (hn : 7≤n) (ho : n%2=1)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) (hfail : ¬reachesOne n)
    (M : ℕ) (hhalf : orderHalfAvailable n M) :
    orderGoodCount n M<8*orderResidualCount n M := by
  by_contra h
  exact minimal_failure_forbids_exits hsmaller hfail
    (order_half_and_balance_yields_exit hn ho M hhalf (by omega))

theorem minimal_failure_order_balance_without_subtraction {n : ℕ}
    (hn : 7≤n) (ho : n%2=1)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) (hfail : ¬reachesOne n)
    (M : ℕ) (hhalf : orderHalfAvailable n M) :
    orderGoodCount n M+1≤8*orderResidualCount n M := by
  have hh := minimal_failure_order_strict_balance hn ho hsmaller hfail M hhalf
  omega

/-- A sharper product lower bound, at the CURRENT capture checkpoint only. -/
theorem minimal_failure_order_product_threshold {n : ℕ} (hn : 7≤n) (ho : n%2=1)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) (hfail : ¬reachesOne n)
    (M : ℕ) (hhalf : orderHalfAvailable n M) :
    (20*(n:ℚ)-36)/(15*(n:ℚ)-41)≤orderProduct n M := by
  obtain ⟨a,r,s,hpos,haodd,hsource,hmeet⟩ := hhalf
  have hge : n≤a := by
    by_contra h
    apply minimal_failure_forbids_exits hsmaller hfail
    refine ⟨a,orderTime n M+s,r,hpos,haodd,by omega,?_⟩
    rw [orbit_shift]
    exact hmeet.symm
  have hnq : (7:ℚ)≤n := by exact_mod_cast hn
  have ha : (n:ℚ)≤a := by exact_mod_cast hge
  have hx : (2:ℚ)*a+1=orderState n M := by exact_mod_cast hsource
  have he := order_physical_envelope ho M
  unfold recoveryPotential at he
  apply (div_le_iff₀ (show (0:ℚ)<15*(n:ℚ)-41 by linarith)).mpr
  nlinarith

/-- Independently of any capture, sufficiently many favorable blocks give
actual descent. No assumption that this count occurs is introduced. -/
theorem order_six_surplus_descends {n : ℕ} (hn : 7≤n) (ho : n%2=1) (M : ℕ)
    (hbalance : 6+8*orderResidualCount n M≤orderGoodCount n M) :
    orderState n M<n := by
  have hp : (8/3:ℚ)*orderProduct n M<1 := by
    simpa only [orderProduct,mul_assoc] using order_six_surplus_product_lt_one hbalance
  have hnq : (7:ℚ)≤n := by exact_mod_cast hn
  have hU : (0:ℚ)<recoveryPotential n := by unfold recoveryPotential;linarith
  have hm := mul_lt_mul_of_pos_right hp hU
  have he := order_origin_scaled_envelope hn ho M
  have hh : recoveryPotential (orderState n M)<recoveryPotential n := by nlinarith
  unfold recoveryPotential at hh
  have hq : (orderState n M:ℚ)<n := by linarith
  exact_mod_cast hq

theorem order_never_descends_count_bound {n : ℕ} (hn : 7≤n) (ho : n%2=1)
    (hsurvive : ∀ i,n≤orbit n i) (M : ℕ) :
    orderGoodCount n M≤5+8*orderResidualCount n M ∧
      M≤5+9*orderResidualCount n M := by
  have hgood : orderGoodCount n M≤5+8*orderResidualCount n M := by
    by_contra h
    have hd := order_six_surplus_descends hn ho M (by omega)
    have hs := hsurvive (orderTime n M)
    change n≤orderState n M at hs
    omega
  have hc := order_counts_partition n M
  omega

end CollatzBandExit
