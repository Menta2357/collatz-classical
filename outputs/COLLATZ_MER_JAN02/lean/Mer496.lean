import Mer495
namespace Mer496
open TerrasClock Mer495

theorem powers {M t q : Nat} (hq : q≤t)
    (good : Mer494.outside M t q=false) :
    2^(A M*t) ≤ (3^q)^D M ∧ (3^q)^D M ≤ 2^(U M*t) := by
  simp only [Mer494.outside,decide_eq_false_iff_not] at good
  have bal : (M-2)*t ≤ 2*M*q ∧ 2*M*q ≤ (M+2)*t := by
    rw [Nat.sub_mul,Nat.add_mul]
    rw [Nat.mul_sub,Nat.add_mul,Nat.mul_assoc 2 M t,Nat.mul_assoc 2 M q] at good
    have := Nat.mul_le_mul_left M hq
    rw [Nat.mul_assoc 2 M q]
    omega
  rw [← Nat.pow_mul,show q*D M=M*(2*M*q) by unfold D; rw [Nat.pow_two]; ac_rfl,
    Nat.pow_mul 3 M]
  constructor
  · rw [show A M*t=p M*((M-2)*t) by unfold A; ac_rfl,Nat.pow_mul 2]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.log2_self_le
      (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3) (n:=M)))) _)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) bal.1)
  · rw [show U M*t=(p M+1)*((M+2)*t) by unfold U; ac_rfl,Nat.pow_mul 2]
    exact Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) bal.2)
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _)

theorem geometry {M h t z : Nat} (hm : 64≤M) (lo : 2^h≤z) (hi : z<2^(h+1))
    (le : t≤h) (good : Mer494.bad M t z=false) :
    let w := orbit z t
    0<w ∧ Mer495.next M t ≤ w.log2 ∧ w.log2 ≤ h ∧
      D M*w.log2 + D M*t ≤ D M*h + U M*t + D M := by
  intro w
  have dp := positive hm
  obtain ⟨l,u⟩ := powers (Mer494.odds z t) good
  obtain ⟨a,b⟩ := Mer479.locate (w:=w) le ⟨lo,hi,rfl⟩
  unfold Mer479.M Mer478.p at a b
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<2))
    (Nat.pow_pos (by decide : 0<3))) a
  have low : Mer495.next M t ≤ w.log2 := by
    apply (Nat.le_log2 (Nat.ne_of_gt pos)).mpr
    apply Nat.le_of_not_gt
    intro g
    apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_left g (Nat.ne_of_gt dp))
    change (2^Mer495.next M t)^D M ≤ w^D M
    rw [← Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.div_mul_le_self (A M*t) (D M)))
    apply Nat.le_trans l
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (by decide))) a) _
  have top : w.log2*D M < (h-t+1)*D M + U M*t := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.pow_mul,Nat.pow_add,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt pos)) _)
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left b (Nat.ne_of_gt dp))
    rw [Nat.mul_pow,Nat.pow_succ 2 (h-t),Nat.mul_comm 2 (2^(h-t))]
    exact Nat.mul_le_mul_left _ u
  rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul,Nat.mul_comm h,Nat.mul_comm t (D M),
    Nat.mul_comm w.log2] at top
  have mono := Nat.mul_le_mul_left (D M) le
  have cap := (constants hm).2.2.2.1
  have small := Nat.mul_le_mul_right t (show U M≤D M by omega)
  refine ⟨pos,low,?_,by omega⟩
  apply Nat.le_of_not_gt
  intro g
  have big := Nat.mul_le_mul_left (D M) (show h+1≤w.log2 by omega)
  rw [Nat.mul_add,Nat.mul_one] at big
  omega

theorem telescope {M h j t : Nat} (hm : 64≤M)
    (bound : D M*j+D M*t ≤ D M*h+U M*t+D M) :
    M*(j+t) ≤ M*(h+Mer495.next M t+2)+4*t := by
  have dp := positive hm
  have gap := Nat.mul_le_mul_right t (constants hm).2.2.2.2
  rw [Nat.mul_assoc,Nat.sub_mul,Nat.mul_assoc 4,Nat.mul_comm (D M) t] at gap
  have floor : A M*t < D M*(Mer495.next M t+1) :=
    Nat.lt_mul_div_succ _ dp
  rw [Nat.mul_add,Nat.mul_one] at floor
  have step : D M*(j+t) ≤ D M*(h+Mer495.next M t+2)+(U M*t-A M*t) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ dp
  rw [Nat.mul_add (D M) (M*_),Nat.mul_left_comm (D M) M,
    Nat.mul_left_comm (D M) M,Nat.mul_left_comm (D M) 4,Nat.mul_comm (D M) t]
  have e := Nat.mul_le_mul_left M step
  rw [Nat.mul_add M (D M * _) (U M*t-A M*t)] at e
  exact Nat.le_trans e (Nat.add_le_add_left gap _)

theorem physical {M t z : Nat} (hm : 64≤M) (pos : 0<z) (le : t≤z.log2)
    (good : Mer494.bad M t z=false) :
    let w := orbit z t
    0<w ∧ Mer495.next M t≤w.log2 ∧ w.log2≤z.log2 ∧
      M*(w.log2+t) ≤ M*(z.log2+Mer495.next M t+2)+4*t := by
  obtain ⟨p0,l,u,g⟩ := geometry hm (Nat.log2_self_le (Nat.ne_of_gt pos))
    Nat.lt_log2_self le good
  exact ⟨p0,l,u,telescope hm g⟩

end Mer496
