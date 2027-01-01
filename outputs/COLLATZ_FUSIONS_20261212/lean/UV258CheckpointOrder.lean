import UV258OrderAlgebra
import UV258PhysicalSource
import PhysicalOrderCapture

set_option Elab.async false
namespace CollatzBandExit

/-- A relaxed balance on completed blocks forces the height needed by the
ternary source. The checkpoint and its upper envelope are physical. -/
theorem uv258_order_capture_height {n : ℕ} (hn : 13 ≤ n) (ho : n%2=1)
    (M : ℕ) {s : ℕ} (hs : 1≤s)
    (hbalance : 8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2) :
    (orderState n M:ℚ)+1 <
      ((3:ℚ)^s/(2:ℚ)^(s-1))*((n:ℚ)+1) := by
  let A : ℚ := (3:ℚ)^s/(2:ℚ)^(s-1)
  let L : ℚ := (2/3:ℚ)*A
  have hp : orderProduct n M ≤ (32/27:ℚ)^(2*s+2) := by
    exact uv258_allowance_product (by omega)
  have hscale : (32/27:ℚ)^(2*s+2)<L := by
    simpa only [L,A,mul_div_assoc] using uv258_scale_growth hs
  have hunit : (1:ℚ)≤(32/27:ℚ)^(2*s+2) := one_le_pow₀ (by norm_num)
  have hL : (1:ℚ)<L := lt_of_le_of_lt hunit hscale
  have hPi : orderProduct n M<L := lt_of_le_of_lt hp hscale
  have hnq : (13:ℚ)≤n := by exact_mod_cast hn
  have hB : (0:ℚ)<(15*(n:ℚ)-41)/2 := by linarith
  have hm := mul_lt_mul_of_pos_right hPi hB
  have he := order_physical_envelope ho M
  have hh := lt_of_le_of_lt he hm
  unfold recoveryPotential at hh
  have hLA : L=(2/3:ℚ)*A := rfl
  change (orderState n M:ℚ)+1<A*((n:ℚ)+1)
  nlinarith

/-- The source identity transports the height certificate to an integer
source below the original seed, without resetting that seed. -/
theorem uv258_order_source_lt {n M s z : ℕ} (hn : 13≤n) (ho : n%2=1)
    (hs : 1≤s)
    (hbalance : 8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2)
    (hidentity : 3^s*(z+1)=2^(s-1)*(orderState n M+1)) : z<n := by
  have hh := uv258_order_capture_height hn ho M hs hbalance
  have hd : (0:ℚ)<(2:ℚ)^(s-1) := by positivity
  have hp : (0:ℚ)<(3:ℚ)^s := by positivity
  have hi : (3:ℚ)^s*((z:ℚ)+1)=
      (2:ℚ)^(s-1)*((orderState n M:ℚ)+1) := by exact_mod_cast hidentity
  have hm := mul_lt_mul_of_pos_left hh hd
  have hc : (2:ℚ)^(s-1)*
      (((3:ℚ)^s/(2:ℚ)^(s-1))*((n:ℚ)+1))=
      (3:ℚ)^s*((n:ℚ)+1) := by field_simp
  rw [hc,←hi] at hm
  have hq : (z:ℚ)<n := by nlinarith
  exact_mod_cast hq

/-- Physical coalescence with a smaller positive odd source. Neither source
minimality nor the availability of these checkpoints is assumed universally. -/
theorem uv258_order_yields_exit {n M u s v z : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hXu : orderState n M+1=16*u) (hu : u%8=5)
    (hdiv : 3^s*v=u) (hz : z+1=2^(s+3)*v)
    (hbalance : 8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2) :
    smallerSourceExit n := by
  have hphysical := uv258_physical_source hs hXu hu hdiv hz
  have hid := uv258_source_identity hs hXu hdiv hz
  have hlt := uv258_order_source_lt hn ho hs hbalance hid
  refine ⟨z,orderTime n M+4,s+4,hphysical.1,hphysical.2.1,hlt,?_⟩
  rw [orbit_shift]
  exact hphysical.2.2.1.symm

/-- Convergence transfer retains the explicit induction hypothesis on the
original seed, rather than transferring minimality to a checkpoint. -/
theorem uv258_order_reaches_one {n M u s v z : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hXu : orderState n M+1=16*u) (hu : u%8=5)
    (hdiv : 3^s*v=u) (hz : z+1=2^(s+3)*v)
    (hbalance : 8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a) : reachesOne n := by
  exact reaches_one_of_smaller_source_exit hsmaller
    (uv258_order_yields_exit hn ho hs hXu hu hdiv hz hbalance)

/-- Safe additive form of the count obstruction; in particular R=0 is
excluded here, rather than hidden by truncated natural subtraction. -/
theorem uv258_minimal_failure_count_bound {n M u s v z : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hXu : orderState n M+1=16*u) (hu : u%8=5)
    (hdiv : 3^s*v=u) (hz : z+1=2^(s+3)*v)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a)
    (hfail : ¬reachesOne n) :
    orderGoodCount n M+2*s+3 ≤ 8*orderResidualCount n M ∧
      M+2*s+3 ≤ 9*orderResidualCount n M := by
  have hnot : ¬8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2 := by
    intro hb
    exact hfail (uv258_order_reaches_one hn ho hs hXu hu hdiv hz hb hsmaller)
  have hcounts := order_counts_partition n M
  omega

/-- Source existence is constructed, not assumed; the only arithmetic
availability inputs are the actual C4 cylinder and ternary divisibility. -/
theorem uv258_order_activation_of_divisibility {n M u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hXu : orderState n M+1=16*u) (hu : u%8=5)
    (hdiv : 3^s ∣ u)
    (hbalance : 8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2) :
    smallerSourceExit n := by
  obtain ⟨v,hv⟩ := hdiv
  have hvpos : 0<v := by
    by_contra hh
    have hvzero : v=0 := by omega
    simp only [hvzero,mul_zero] at hv
    omega
  have hprod : 0<2^(s+3)*v := by positivity
  have hz : (2^(s+3)*v-1)+1=2^(s+3)*v := by omega
  exact uv258_order_yields_exit hn ho hs hXu hu hv.symm hz hbalance

/-- The count obstruction with no pre-existing source variable. -/
theorem uv258_minimal_failure_order_bound {n M u s : ℕ}
    (hn : 13≤n) (ho : n%2=1) (hs : 1≤s)
    (hXu : orderState n M+1=16*u) (hu : u%8=5)
    (hdiv : 3^s ∣ u)
    (hsmaller : ∀ a<n,0<a → a%2=1 → reachesOne a)
    (hfail : ¬reachesOne n) :
    orderGoodCount n M+2*s+3 ≤ 8*orderResidualCount n M ∧
      M+2*s+3 ≤ 9*orderResidualCount n M := by
  have hnot : ¬8*orderResidualCount n M ≤ orderGoodCount n M+2*s+2 := by
    intro hb
    exact minimal_failure_forbids_exits hsmaller hfail
      (uv258_order_activation_of_divisibility hn ho hs hXu hu hdiv hb)
  have hcounts := order_counts_partition n M
  omega

end CollatzBandExit
