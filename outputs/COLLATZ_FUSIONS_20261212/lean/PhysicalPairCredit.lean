import UV258CheckpointOrder

set_option Elab.async false
namespace CollatzBandExit

/-- Counts starts of C4 only after both of its parser blocks have finished. -/
def orderPairCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m+2 => orderPairCount n (m+1)+if orderState n m%128=79 then 1 else 0

def orderPairProduct (n M : ℕ) : ℚ :=
  orderProduct n M*(2651/6696:ℚ)^orderPairCount n M

/-- The same parser is used: a C4 spans one R of length3 and one G of length1. -/
theorem order_c4_pair_chart {n i : ℕ} (hc : orderState n i%128=79) :
    ∃ t : ℕ, orderState n i=128*t+79 ∧
      orderState n (i+1)=432*t+269 ∧ orderState n (i+2)=162*t+101 := by
  let t := orderState n i/128
  have hx : orderState n i=128*t+79 := by dsimp [t];omega
  have hr : orderResidual (orderState n i)=true := by
    have hmod : orderState n i%32=15 := by omega
    simp [orderResidual,expandedResidualOddResidues,hmod]
  have hlen := order_residual_forces_three hr
  have h1 : step (128*t+79)=192*t+119 :=
    step_eq_of_odd_factor (by ring : 3*(128*t+79)+1=2^1*(192*t+119)) (by omega)
  have h2 : step (192*t+119)=288*t+179 :=
    step_eq_of_odd_factor (by ring : 3*(192*t+119)+1=2^1*(288*t+179)) (by omega)
  have h3 : step (288*t+179)=432*t+269 :=
    step_eq_of_odd_factor (by ring : 3*(288*t+179)+1=2^1*(432*t+269)) (by omega)
  have h4 : step (432*t+269)=162*t+101 :=
    step_eq_of_odd_factor (by ring : 3*(432*t+269)+1=2^3*(162*t+101)) (by omega)
  have hnext : orderState n (i+1)=432*t+269 := by
    rw [order_state_succ,hlen,hx]
    simp [orbit_succ,orbit_zero,h1,h2,h3]
  have hlen1 : orderBlockLength (orderState n (i+1))=1 := by
    have hm : orderState n (i+1)%4=1 := by omega
    simp [orderBlockLength,hm]
  have hend : orderState n (i+2)=162*t+101 := by
    rw [show i+2=(i+1)+1 by omega,order_state_succ,hlen1,hnext]
    simpa [orbit_succ,orbit_zero] using h4
  exact ⟨t,hx,hnext,hend⟩

theorem order_c4_residual {n i : ℕ} (hc : orderState n i%128=79) :
    orderResidual (orderState n i)=true := by
  have hmod : orderState n i%32=15 := by omega
  simp [orderResidual,expandedResidualOddResidues,hmod]

theorem order_c4_next_good {n i : ℕ} (hc : orderState n i%128=79) :
    orderResidual (orderState n (i+1))=false ∧ orderState n (i+1)%128≠79 := by
  obtain ⟨t,hx,hm,hy⟩ := order_c4_pair_chart hc
  have hr : orderResidual (orderState n (i+1))=false := by
    apply (order_residual_eq_false_iff _).mpr
    simp only [expandedResidualOddResidues,Finset.mem_insert,Finset.mem_singleton]
    omega
  exact ⟨hr,by omega⟩

theorem order_c4_counts {n i : ℕ} (hc : orderState n i%128=79) :
    orderGoodCount n (i+2)=orderGoodCount n i+1 ∧
      orderResidualCount n (i+2)=orderResidualCount n i+1 := by
  have hr := order_c4_residual hc
  have hg := (order_c4_next_good hc).1
  simp [show i+2=(i+1)+1 by omega,orderGoodCount,orderResidualCount,hr,hg]

theorem order_c4_pair_potential {n i : ℕ} (hc : orderState n i%128=79) :
    recoveryPotential (orderState n (i+2)) ≤
      (241/186:ℚ)*recoveryPotential (orderState n i) := by
  obtain ⟨t,hx,hm,hy⟩ := order_c4_pair_chart hc
  rw [hx,hy]
  unfold recoveryPotential
  push_cast
  nlinarith [show (0:ℚ)≤t by positivity]

/-- Exact definition of J: one count for each C4 start whose two blocks end by M. -/
theorem order_pair_count_sum (n M : ℕ) :
    orderPairCount n M = ∑i∈Finset.range (M-1),if orderState n i%128=79 then 1 else 0 := by
  induction M with
  | zero => simp [orderPairCount]
  | succ M ih =>
    cases M with
    | zero => simp [orderPairCount]
    | succ k =>
      simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Finset.sum_range_succ,
        orderPairCount] using congrArg
          (fun a : ℕ => a+(if orderState n k%128=79 then 1 else 0)) ih

theorem order_pair_count_skip {n i : ℕ} (hc : orderState n i%128=79) :
    orderPairCount n (i+2)=orderPairCount n i+1 := by
  have hprev : orderPairCount n (i+1)=orderPairCount n i := by
    cases i with
    | zero => rfl
    | succ j =>
      have hnot : orderState n j%128≠79 := by
        intro hj
        exact (order_c4_next_good hj).2 hc
      simp [Nat.succ_eq_add_one,orderPairCount,hnot]
  simp only [orderPairCount,if_pos hc,hprev]

theorem order_pair_product_skip {n i : ℕ} (hc : orderState n i%128=79) :
    orderPairProduct n (i+2)=(241/186:ℚ)*orderPairProduct n i := by
  obtain ⟨hg,hr⟩ := order_c4_counts hc
  have hj := order_pair_count_skip hc
  unfold orderPairProduct orderProduct
  rw [hg,hr,hj,pow_succ,pow_succ,pow_succ]
  ring

theorem order_pair_product_single {n i : ℕ} (hc : orderState n i%128≠79) :
    orderPairProduct n (i+2)=
      (if orderResidual (orderState n (i+1)) then (128/33:ℚ) else 27/32)*
        orderPairProduct n (i+1) := by
  unfold orderPairProduct
  rw [orderPairCount,if_neg hc,Nat.add_zero,
    show i+2=(i+1)+1 by omega,order_product_succ]
  ring

/-- Physical envelope with completed non-overlapping C4 pairs; neither J nor
block bounds are supplied as free hypotheses. -/
theorem order_pair_physical_envelope {n : ℕ} (ho : n%2=1) (M : ℕ) :
    recoveryPotential (orderState n M) ≤
      orderPairProduct n M*((15*(n:ℚ)-41)/2) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    cases M with
    | zero => simpa [orderPairProduct,orderPairCount] using order_physical_envelope ho 0
    | succ k =>
      cases k with
      | zero => simpa [orderPairProduct,orderPairCount] using order_physical_envelope ho 1
      | succ i =>
        change recoveryPotential (orderState n (i+2)) ≤ _
        by_cases hc : orderState n i%128=79
        · have hl := order_c4_pair_potential hc
          have hp := ih i (by omega)
          have hm := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℚ)≤241/186)
          rw [order_pair_product_skip hc]
          calc
            _ ≤ (241/186:ℚ)*recoveryPotential (orderState n i) := hl
            _ ≤ (241/186:ℚ)*(orderPairProduct n i*((15*(n:ℚ)-41)/2)) := hm
            _ = _ := by ring
        · have hp := ih (i+1) (by omega)
          have hb := order_physical_block_envelope (order_checkpoint_odd ho (i+1))
            (order_checkpoint_not_three n (i+1))
          have hf : (0:ℚ)≤if orderResidual (orderState n (i+1)) then (128/33:ℚ) else 27/32 := by
            split_ifs <;> norm_num
          rw [order_pair_product_single hc]
          calc
            _ ≤ (if orderResidual (orderState n (i+1)) then (128/33:ℚ) else 27/32)*
                recoveryPotential (orderState n (i+1)) := by
              simpa only [show i+2=(i+1)+1 by omega,order_state_succ] using hb
            _ ≤ (if orderResidual (orderState n (i+1)) then (128/33:ℚ) else 27/32)*
                (orderPairProduct n (i+1)*((15*(n:ℚ)-41)/2)) :=
              mul_le_mul_of_nonneg_left hp hf
            _ = _ := by ring

/-- Disjoint completed pairs cannot outnumber either of their real block types. -/
theorem order_pair_count_le_counts (n M : ℕ) :
    orderPairCount n M≤orderGoodCount n M ∧
      orderPairCount n M≤orderResidualCount n M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    cases M with
    | zero => simp [orderPairCount,orderGoodCount,orderResidualCount]
    | succ k =>
      cases k with
      | zero => simp [orderPairCount,orderGoodCount,orderResidualCount]
      | succ i =>
        change orderPairCount n (i+2)≤_ ∧ orderPairCount n (i+2)≤_
        by_cases hc : orderState n i%128=79
        · have hi := ih i (by omega)
          have hj := order_pair_count_skip hc
          obtain ⟨hg,hr⟩ := order_c4_counts hc
          simp only [Nat.add_assoc,Nat.reduceAdd] at *
          omega
        · have hi := ih (i+1) (by omega)
          have hj : orderPairCount n (i+2)=orderPairCount n (i+1) := by
            simp [orderPairCount,hc]
          have hg : orderGoodCount n (i+1)≤orderGoodCount n (i+2) := by
            change orderGoodCount n (i+1)≤orderGoodCount n (i+1)+
              (if orderResidual (orderState n (i+1)) then 0 else 1)
            omega
          have hr : orderResidualCount n (i+1)≤orderResidualCount n (i+2) := by
            change orderResidualCount n (i+1)≤orderResidualCount n (i+1)+
              (if orderResidual (orderState n (i+1)) then 1 else 0)
            omega
          simp only [Nat.add_assoc,Nat.reduceAdd] at *
          omega

theorem order_pair_credit_constants :
    (27/32:ℚ)^6<99/256 ∧ (99/256:ℚ)<2651/6696 ∧
      (2651/6696:ℚ)<(27/32:ℚ)^5 := by norm_num

/-- Five credits are a replacement of an upper bound, not a claim that
an actual C4 pair contracts: its kappa=241/186 remains greater than one. -/
theorem order_pair_credit_product (n M : ℕ) :
    orderPairProduct n M≤
      (27/32:ℚ)^(orderGoodCount n M+5*orderPairCount n M)*
        (128/33:ℚ)^orderResidualCount n M := by
  have hp : ∀ j : ℕ,(2651/6696:ℚ)^j≤((27/32:ℚ)^5)^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ,pow_succ]
      exact mul_le_mul ih order_pair_credit_constants.2.2.le (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (hp (orderPairCount n M)) (order_product_pos n M).le
  calc
    _ ≤ orderProduct n M*((27/32:ℚ)^5)^orderPairCount n M := hh
    _ = _ := by unfold orderProduct;rw [pow_add,pow_mul];ring

/-- The improved physical envelope with five credits per COMPLETE pair. -/
theorem order_pair_credited_envelope {n : ℕ} (hn : 13≤n) (ho : n%2=1) (M : ℕ) :
    recoveryPotential (orderState n M)≤
      ((27/32:ℚ)^(orderGoodCount n M+5*orderPairCount n M)*
        (128/33:ℚ)^orderResidualCount n M)*((15*(n:ℚ)-41)/2) := by
  have hnq : (13:ℚ)≤n := by exact_mod_cast hn
  have hb : (0:ℚ)≤(15*(n:ℚ)-41)/2 := by linarith
  exact le_trans (order_pair_physical_envelope ho M)
    (mul_le_mul_of_nonneg_right (order_pair_credit_product n M) hb)

/-- A sufficient surplus of four forces actual descent for origins at least13. -/
theorem order_pair_four_surplus_descends {n : ℕ} (hn : 13≤n) (ho : n%2=1) (M : ℕ)
    (hbalance : 8*orderResidualCount n M+4≤orderGoodCount n M+5*orderPairCount n M) :
    orderState n M<n := by
  let H := orderGoodCount n M+5*orderPairCount n M
  have hh : 8*orderResidualCount n M≤H-4 := by dsimp [H];omega
  have hp := order_balanced_product_le_one hh
  have heq : H=4+(H-4) := by dsimp [H];omega
  have hprod : (27/32:ℚ)^H*(128/33:ℚ)^orderResidualCount n M≤(27/32:ℚ)^4 := by
    calc
      _ = (27/32:ℚ)^4*((27/32:ℚ)^(H-4)*(128/33:ℚ)^orderResidualCount n M) := by
        conv_lhs => rw [heq,pow_add]
        ring
      _ ≤ (27/32:ℚ)^4*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := mul_one _
  have hnq : (13:ℚ)≤n := by exact_mod_cast hn
  have hB : (0:ℚ)≤(15*(n:ℚ)-41)/2 := by linarith
  have he := order_pair_credited_envelope hn ho M
  have hm := mul_le_mul_of_nonneg_right hprod hB
  have hsmall : (27/32:ℚ)^4*((15*(n:ℚ)-41)/2)<recoveryPotential n := by
    unfold recoveryPotential
    norm_num
    linarith
  have hf := lt_of_le_of_lt (le_trans he hm) hsmall
  unfold recoveryPotential at hf
  have hq : (orderState n M:ℚ)<n := by linarith
  exact_mod_cast hq

/-- Three suffice from23, with its exact origin threshold retained. -/
theorem order_pair_three_surplus_descends {n : ℕ} (hn : 23≤n) (ho : n%2=1) (M : ℕ)
    (hbalance : 8*orderResidualCount n M+3≤orderGoodCount n M+5*orderPairCount n M) :
    orderState n M<n := by
  let H := orderGoodCount n M+5*orderPairCount n M
  have hh : 8*orderResidualCount n M≤H-3 := by dsimp [H];omega
  have hp := order_balanced_product_le_one hh
  have heq : H=3+(H-3) := by dsimp [H];omega
  have hprod : (27/32:ℚ)^H*(128/33:ℚ)^orderResidualCount n M≤(27/32:ℚ)^3 := by
    calc
      _ = (27/32:ℚ)^3*((27/32:ℚ)^(H-3)*(128/33:ℚ)^orderResidualCount n M) := by
        conv_lhs => rw [heq,pow_add]
        ring
      _ ≤ (27/32:ℚ)^3*1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := mul_one _
  have hnq : (23:ℚ)≤n := by exact_mod_cast hn
  have hB : (0:ℚ)≤(15*(n:ℚ)-41)/2 := by linarith
  have he := order_pair_credited_envelope (by omega) ho M
  have hm := mul_le_mul_of_nonneg_right hprod hB
  have hsmall : (27/32:ℚ)^3*((15*(n:ℚ)-41)/2)<recoveryPotential n := by
    unfold recoveryPotential
    norm_num
    linarith
  have hf := lt_of_le_of_lt (le_trans he hm) hsmall
  unfold recoveryPotential at hf
  have hq : (orderState n M:ℚ)<n := by linarith
  exact_mod_cast hq

theorem order_pair_non_descent_bound {n : ℕ} (hn : 23≤n) (ho : n%2=1) (M : ℕ)
    (hsurvive : n≤orderState n M) :
    orderGoodCount n M+5*orderPairCount n M≤8*orderResidualCount n M+2 ∧
      M+5*orderPairCount n M≤9*orderResidualCount n M+2 := by
  have hnot : ¬8*orderResidualCount n M+3≤orderGoodCount n M+5*orderPairCount n M := by
    intro h
    have hd := order_pair_three_surplus_descends hn ho M h
    omega
  have hc := order_counts_partition n M
  omega

end CollatzBandExit
