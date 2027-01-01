import OrderBlockBounds
import EpisodeComposition

set_option Elab.async false
namespace CollatzBandExit

/-- Deterministic clock from the first return; the seed itself is not reset. -/
def orderTime (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => orderTime n j+orderBlockLength (orbit n (orderTime n j))
def orderState (n j : ℕ) : ℕ := orbit n (orderTime n j)
def orderGoodCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => orderGoodCount n j+if orderResidual (orderState n j) then 0 else 1
def orderResidualCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => orderResidualCount n j+if orderResidual (orderState n j) then 1 else 0
def orderProduct (n j : ℕ) : ℚ :=
  (27/32:ℚ)^orderGoodCount n j*(128/33:ℚ)^orderResidualCount n j

@[simp] theorem order_time_zero (n : ℕ) : orderTime n 0=1 := rfl
@[simp] theorem order_time_succ (n j : ℕ) :
    orderTime n (j+1)=orderTime n j+orderBlockLength (orderState n j) := rfl

theorem order_time_bounds (n j : ℕ) : 1+j≤orderTime n j ∧ orderTime n j≤1+3*j := by
  induction j with
  | zero => norm_num [orderTime]
  | succ j ih =>
    have hh := order_block_bounds1_3 (orderState n j)
    rw [order_time_succ]
    omega

theorem order_time_strictMono (n : ℕ) : StrictMono (orderTime n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hh := order_block_bounds1_3 (orderState n j)
  rw [order_time_succ]
  omega

/-- Every return at or after1 lies in exactly one completed/active interval. -/
theorem order_intervals_partition (n t : ℕ) (ht : 1≤t) :
    ∃! j : ℕ, orderTime n j≤t ∧ t<orderTime n (j+1) := by
  have hex : ∃ k : ℕ, t<orderTime n k := ⟨t,by have := order_time_bounds n t;omega⟩
  let k := Nat.find hex
  have hk : t<orderTime n k := Nat.find_spec hex
  have hkpos : 0<k := by
    by_contra h
    have he : k=0 := by omega
    rw [he,order_time_zero] at hk
    omega
  let j := k-1
  have hjk : j+1=k := by dsimp [j];omega
  have hjlt : j<k := by omega
  have hbefore : orderTime n j≤t := by
    have hh := Nat.find_min hex hjlt
    exact Nat.le_of_not_gt hh
  refine ⟨j,⟨hbefore,by simpa only [hjk] using hk⟩,?_⟩
  intro a ha
  have hm := (order_time_strictMono n).monotone
  by_cases hja : j<a
  · have hh := hm (show j+1≤a by omega)
    rw [hjk] at hh
    omega
  · by_cases haj : a<j
    · have hh := hm (show a+1≤j by omega)
      omega
    · omega

theorem order_state_succ (n j : ℕ) :
    orderState n (j+1)=orbit (orderState n j) (orderBlockLength (orderState n j)) := by
  unfold orderState
  rw [order_time_succ,orbit_shift]
  rfl

theorem order_checkpoint_odd {n : ℕ} (ho : n%2=1) (j : ℕ) : orderState n j%2=1 :=
  orbit_odd ho _

theorem order_checkpoint_not_three (n j : ℕ) : orderState n j%3≠0 := by
  exact orbit_not_dvd_three (by have := order_time_bounds n j;omega)

theorem order_counts_partition (n j : ℕ) : orderGoodCount n j+orderResidualCount n j=j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases h : orderResidual (orderState n j) <;>
      simp [orderGoodCount,orderResidualCount,h] <;> omega

theorem order_good_count_sum (n M : ℕ) :
    orderGoodCount n M=∑j∈Finset.range M,if orderResidual (orderState n j) then 0 else 1 := by
  induction M with
  | zero => simp [orderGoodCount]
  | succ M ih => simp only [orderGoodCount,Finset.sum_range_succ,ih]

theorem order_residual_count_sum (n M : ℕ) :
    orderResidualCount n M=∑j∈Finset.range M,if orderResidual (orderState n j) then 1 else 0 := by
  induction M with
  | zero => simp [orderResidualCount]
  | succ M ih => simp only [orderResidualCount,Finset.sum_range_succ,ih]

theorem order_product_pos (n M : ℕ) : 0<orderProduct n M := by
  unfold orderProduct
  positivity

theorem order_product_succ (n j : ℕ) :
    orderProduct n (j+1)=(if orderResidual (orderState n j) then (128/33:ℚ) else 27/32)*orderProduct n j := by
  by_cases h : orderResidual (orderState n j)=true
  · simp [orderProduct,orderGoodCount,orderResidualCount,h,pow_succ];ring
  · simp [orderProduct,orderGoodCount,orderResidualCount,h,pow_succ];ring

/-- The block hypotheses are DERIVED from the real schedule, never assumed. -/
theorem order_physical_product_envelope {n : ℕ} (ho : n%2=1) (M : ℕ) :
    recoveryPotential (orderState n M)≤orderProduct n M*recoveryPotential (step n) := by
  induction M with
  | zero => simp [orderState,orderTime,orderProduct,orderGoodCount,orderResidualCount,orbit_succ,orbit_zero]
  | succ M ih =>
    have hb := order_physical_block_envelope (order_checkpoint_odd ho M) (order_checkpoint_not_three n M)
    have hf : (0:ℚ)≤if orderResidual (orderState n M) then (128/33:ℚ) else 27/32 := by
      split_ifs <;> norm_num
    calc
      _ ≤ (if orderResidual (orderState n M) then (128/33:ℚ) else 27/32)*recoveryPotential (orderState n M) := by
        rw [order_state_succ]
        exact hb
      _ ≤ (if orderResidual (orderState n M) then (128/33:ℚ) else 27/32)*
        (orderProduct n M*recoveryPotential (step n)) := mul_le_mul_of_nonneg_left ih hf
      _ = _ := by rw [order_product_succ];ring

theorem order_initial_potential_bound {n : ℕ} (ho : n%2=1) :
    recoveryPotential (step n)≤(15*(n:ℚ)-41)/2 := by
  have hd : 2^1∣3*n+1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hh := step_le_of_pow_dvd hd
  norm_num at hh
  have hq : (2:ℚ)*step n≤3*(n:ℚ)+1 := by exact_mod_cast hh
  unfold recoveryPotential
  linarith

theorem order_physical_envelope {n : ℕ} (ho : n%2=1) (M : ℕ) :
    recoveryPotential (orderState n M)≤orderProduct n M*((15*(n:ℚ)-41)/2) :=
  le_trans (order_physical_product_envelope ho M)
    (mul_le_mul_of_nonneg_left (order_initial_potential_bound ho) (order_product_pos n M).le)

theorem order_origin_scaled_envelope {n : ℕ} (hn : 7≤n) (ho : n%2=1) (M : ℕ) :
    recoveryPotential (orderState n M)≤(8/3:ℚ)*orderProduct n M*recoveryPotential n := by
  have hb : (15*(n:ℚ)-41)/2≤(8/3:ℚ)*recoveryPotential n := by
    have hh : (7:ℚ)≤n := by exact_mod_cast hn
    unfold recoveryPotential
    linarith
  have hm := mul_le_mul_of_nonneg_left hb (order_product_pos n M).le
  have he := order_physical_envelope ho M
  nlinarith

/-- The q/rho product is NOT substituted for the physical ratio in this ledger. -/
theorem order_checkpoint_history (n M : ℕ) :
    ratio n (orderTime n M)*(orderState n M:ℚ)=(n:ℚ)+additiveCost n (orderTime n M) := by
  simpa only [orderState,additiveCost] using weighted_identity n (orderTime n M)

end CollatzBandExit
