import GeneralTernaryMacro
import PhysicalPairCredit

set_option Elab.async false
namespace CollatzBandExit

/-- UV258's original count allowance applies to every real macro with
m,b≥2, not only C4. Source existence is constructed from divisibility. -/
theorem general_macro_order_activation {n M Y m b u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hm : 2≤m) (hb : 2≤b) (hs : 1≤s)
    (hX : orderState n M+1=2^m*u) (hu : u%2=1) (hY : Y%2=1)
    (hmacro : 2^b*Y+1=3^m*u) (hdiv : 3^s ∣ u)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M+2*s+2) :
    smallerSourceExit n := by
  obtain ⟨v,hv⟩ := hdiv
  have hvpos : 0<v := by
    by_contra hh
    have hvzero : v=0 := by omega
    simp only [hvzero,mul_zero] at hv
    omega
  have hprod : 0<2^(m+s-1)*v := by positivity
  have hz : (2^(m+s-1)*v-1)+1=2^(m+s-1)*v := by omega
  have hp := general_ternary_macro_source hm hb hs hX hu hY hmacro hv.symm hz
  have hid := general_ternary_macro_identity hm hs hX hv.symm hz
  have hlt := uv258_order_source_lt hn ho hs hbalance hid
  refine ⟨2^(m+s-1)*v-1,orderTime n M+m,m+s,hp.1,hp.2.1,hlt,?_⟩
  rw [orbit_shift]
  simpa only [orderState] using hp.2.2.2.1.trans hp.2.2.1.symm

/-- The original-seed ledger is unchanged for the larger macro domain. -/
theorem general_macro_historical_guard {N p X m u s v z : ℕ}
    (hm : 2≤m) (hs : 1≤s) (hx : orbit N p=X)
    (hX : X+1=2^m*u) (hdiv : 3^s*v=u) (hz : z+1=2^(m+s-1)*v) :
    z<N ↔ (2:ℚ)^(s-1)*((N:ℚ)+additiveCost N p+ratio N p)<
      (3:ℚ)^s*ratio N p*((N:ℚ)+1) := by
  exact uv258_historical_guard hx (general_ternary_macro_identity hm hs hX hdiv hz)

/-- The physical pair counter yields a stronger height certificate at the
same checkpoint. No actual occurrence of a sufficient balance is asserted. -/
theorem order_pair_capture_height {n : ℕ} (hn : 13≤n) (ho : n%2=1)
    (M : ℕ) {s : ℕ} (hs : 1≤s)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2) :
    (orderState n M:ℚ)+1<((3:ℚ)^s/(2:ℚ)^(s-1))*((n:ℚ)+1) := by
  let A : ℚ := (3:ℚ)^s/(2:ℚ)^(s-1)
  let L : ℚ := (2/3:ℚ)*A
  have hp : (27/32:ℚ)^(orderGoodCount n M+5*orderPairCount n M)*
      (128/33:ℚ)^orderResidualCount n M≤(32/27:ℚ)^(2*s+2) :=
    uv258_allowance_product (by omega)
  have hscale : (32/27:ℚ)^(2*s+2)<L := by
    simpa only [L,A,mul_div_assoc] using uv258_scale_growth hs
  have hunit : (1:ℚ)≤(32/27:ℚ)^(2*s+2) := one_le_pow₀ (by norm_num)
  have hL : (1:ℚ)<L := lt_of_le_of_lt hunit hscale
  have hPi := lt_of_le_of_lt hp hscale
  have hnq : (13:ℚ)≤n := by exact_mod_cast hn
  have hB : (0:ℚ)<(15*(n:ℚ)-41)/2 := by linarith
  have hm := mul_lt_mul_of_pos_right hPi hB
  have he := order_pair_credited_envelope hn ho M
  have hh := lt_of_le_of_lt he hm
  unfold recoveryPotential at hh
  have hLA : L=(2/3:ℚ)*A := rfl
  change (orderState n M:ℚ)+1<A*((n:ℚ)+1)
  nlinarith

/-- Converts the stronger height estimate to an integer source comparison. -/
theorem order_pair_source_lt {n M s z : ℕ} (hn : 13≤n) (ho : n%2=1)
    (hs : 1≤s)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2)
    (hidentity : 3^s*(z+1)=2^(s-1)*(orderState n M+1)) : z<n := by
  have hh := order_pair_capture_height hn ho M hs hbalance
  have hd : (0:ℚ)<(2:ℚ)^(s-1) := by positivity
  have hp : (0:ℚ)<(3:ℚ)^s := by positivity
  have hi : (3:ℚ)^s*((z:ℚ)+1)=
      (2:ℚ)^(s-1)*((orderState n M:ℚ)+1) := by exact_mod_cast hidentity
  have hm := mul_lt_mul_of_pos_left hh hd
  have hc : (2:ℚ)^(s-1)*(((3:ℚ)^s/(2:ℚ)^(s-1))*((n:ℚ)+1))=
      (3:ℚ)^s*((n:ℚ)+1) := by field_simp
  rw [hc,←hi] at hm
  have hq : (z:ℚ)<n := by nlinarith
  exact_mod_cast hq

/-- Joint integration of the general physical macro and the completed-pair
credit. All coalescence clocks still refer to the original n. -/
theorem general_macro_pair_activation {n M Y m b u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hm : 2≤m) (hb : 2≤b) (hs : 1≤s)
    (hX : orderState n M+1=2^m*u) (hu : u%2=1) (hY : Y%2=1)
    (hmacro : 2^b*Y+1=3^m*u) (hdiv : 3^s ∣ u)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2) :
    smallerSourceExit n := by
  obtain ⟨v,hv⟩ := hdiv
  have hvpos : 0<v := by
    by_contra hh
    have hvzero : v=0 := by omega
    simp only [hvzero,mul_zero] at hv
    omega
  have hprod : 0<2^(m+s-1)*v := by positivity
  have hz : (2^(m+s-1)*v-1)+1=2^(m+s-1)*v := by omega
  have hp := general_ternary_macro_source hm hb hs hX hu hY hmacro hv.symm hz
  have hid := general_ternary_macro_identity hm hs hX hv.symm hz
  have hlt := order_pair_source_lt hn ho hs hbalance hid
  refine ⟨2^(m+s-1)*v-1,orderTime n M+m,m+s,hp.1,hp.2.1,hlt,?_⟩
  rw [orbit_shift]
  simpa only [orderState] using hp.2.2.2.1.trans hp.2.2.1.symm

theorem general_macro_pair_minimal_failure_bound {n M Y m b u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hm : 2≤m) (hb : 2≤b) (hs : 1≤s)
    (hX : orderState n M+1=2^m*u) (hu : u%2=1) (hY : Y%2=1)
    (hmacro : 2^b*Y+1=3^m*u) (hdiv : 3^s ∣ u)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) (hfail : ¬reachesOne n) :
    orderGoodCount n M+5*orderPairCount n M+2*s+3≤8*orderResidualCount n M ∧
      M+5*orderPairCount n M+2*s+3≤9*orderResidualCount n M := by
  have hnot : ¬8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2 := by
    intro hbala
    exact minimal_failure_forbids_exits hsmaller hfail
      (general_macro_pair_activation hn ho hm hb hs hX hu hY hmacro hdiv hbala)
  have hc := order_counts_partition n M
  omega

/-- UV259's original C4 activation, with source construction and credit only
for earlier completed pairs. The C4 starting at M is not yet credited. -/
theorem order_pair_c4_activation {n M u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hX : orderState n M+1=16*u) (hu : u%8=5) (hdiv : 3^s ∣ u)
    (hbalance : 8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2) :
    smallerSourceExit n := by
  obtain ⟨v,hv⟩ := hdiv
  have hvpos : 0<v := by
    by_contra hh
    have hvzero : v=0 := by omega
    simp only [hvzero,mul_zero] at hv
    omega
  have hprod : 0<2^(s+3)*v := by positivity
  have hz : (2^(s+3)*v-1)+1=2^(s+3)*v := by omega
  have hp := uv258_physical_source hs hX hu hv.symm hz
  have hid := uv258_source_identity hs hX hv.symm hz
  have hlt := order_pair_source_lt hn ho hs hbalance hid
  refine ⟨2^(s+3)*v-1,orderTime n M+4,s+4,hp.1,hp.2.1,hlt,?_⟩
  rw [orbit_shift]
  exact hp.2.2.1.symm

theorem order_pair_c4_minimal_failure_bound {n M u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hX : orderState n M+1=16*u) (hu : u%8=5) (hdiv : 3^s ∣ u)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) (hfail : ¬reachesOne n) :
    orderGoodCount n M+5*orderPairCount n M+2*s+3≤8*orderResidualCount n M ∧
      M+5*orderPairCount n M+2*s+3≤9*orderResidualCount n M := by
  have hnot : ¬8*orderResidualCount n M≤orderGoodCount n M+5*orderPairCount n M+2*s+2 := by
    intro hbala
    exact minimal_failure_forbids_exits hsmaller hfail
      (order_pair_c4_activation hn ho hs hX hu hdiv hbala)
  have hc := order_counts_partition n M
  omega

end CollatzBandExit
