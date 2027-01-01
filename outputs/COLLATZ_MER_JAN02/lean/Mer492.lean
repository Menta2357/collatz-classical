import Mer491
namespace Mer492
open Mer422 Mer490 TerrasClock
open Mer472 (first layer split)

def mass (v : Nat → Nat) (k : Nat) := 2^(k-v k)
def acc (v : Nat → Nat) : Nat → Nat
  | 0 => mass v 0
  | k+1 => acc v k + mass v (k+1)

variable (v : Nat → Nat) (small : ∀ k, v k ≤ k)
  (one : ∀ k, v (k+1) ≤ v k + 1) (two : ∀ k, v (k+2) ≤ v k + 1)
include small one two in
theorem sumBound (k : Nat) : acc v k ≤ 4*mass v k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [acc]; omega
    | 1 =>
      have m : mass v 0 ≤ mass v 1 := Nat.pow_le_pow_right (by decide)
        (by have := small 1; omega)
      rw [acc,acc,show 0+1=1 by decide]
      omega
    | j+2 =>
      have prev := ih j (by omega)
      have a : mass v (j+1) ≤ mass v (j+2) :=
        Nat.pow_le_pow_right (by decide) (by have h : v (j+2) ≤ v (j+1)+1 := one (j+1); omega)
      have b : mass v j*2 ≤ mass v (j+2) := by
        unfold mass
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by have := two j; have hj := small j; omega)
      rw [acc,acc,show j+1+1=j+2 by omega]
      omega

include small in
theorem complete (P : Nat → Bool) (C : Nat)
    (h : ∀ k, layer P k * 2^v k ≤ C*2^k) (K : Nat) :
    first P (2^(K+1)-1) ≤ C*acc v K := by
  have bound (k : Nat) : layer P k ≤ C*mass v k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<2^v k from Nat.pow_pos (by decide))
    unfold mass
    rw [Nat.mul_assoc,← Nat.pow_add,show k-v k+v k=k from Nat.sub_add_cancel (small k)]
    exact h k
  induction K with
  | zero =>
    rw [split,acc]
    simpa [first,count] using bound 0
  | succ k ih =>
    rw [split,acc,Nat.mul_add]
    exact Nat.add_le_add ih (bound _)

include small one two in
theorem window (P : Nat → Bool) (C : Nat)
    (h : ∀ k, layer P k * 2^v k ≤ C*2^k) (N : Nat) :
    first P N * 2^v N.log2 ≤ (C*4)*N := by
  by_cases zero : N=0
  · simp [zero,first,count]
  let K := N.log2
  have le : N ≤ 2^(K+1)-1 := by have := Nat.lt_log2_self (n := N); unfold K; omega
  have mono : first P N ≤ first P (2^(K+1)-1) := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le le
    unfold first
    rw [e,Mer424.addCount]
    exact Nat.le_add_right ..
  have b := Nat.le_trans mono (Nat.le_trans (complete v small P C h K)
    (Nat.mul_le_mul_left C (sumBound v small one two K)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  change C*(4*mass v K)*2^v K ≤ _
  unfold mass
  rw [← Nat.mul_assoc C,Nat.mul_assoc (C*4),← Nat.pow_add,
    show K-v K+v K=K from Nat.sub_add_cancel (small K)]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le zero)


theorem finite (N : Nat) : first Mer491.P N * 2^b N.log2 ≤ 64*N :=
  window Mer490.b (by intro k; unfold b; omega) (by intro k; unfold b; omega)
    (by intro k; unfold b; omega) Mer491.P 16 Mer491.octave N

theorem density (m N : Nat) (hn : 2^(4080710436*(m+6)) ≤ N) :
    first Mer491.P N * 2^m ≤ N := by
  have pn : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have lo := (Nat.le_log2 (Nat.ne_of_gt pn)).mpr hn
  have up : m+6 ≤ b N.log2 := by unfold b; omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2^6)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.mul_comm N]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) up)) (finite N)


theorem clock (k : Nat) : 100*time k ≤ 393*k := by
  simp only [time, Mer489.time]
  omega

theorem power {i w : Nat} (hi : 0<i) (h : w < 2^(i.log2/4)) : w^4 < i := by
  calc
    _ < (2^(i.log2/4))^4 := Nat.pow_lt_pow_left h (by decide)
    _ ≤ 2^i.log2 := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.log2_self_le (Nat.ne_of_gt hi)

theorem terminal {i : Nat} (hi : 0<i) (good : Mer491.P i=false) :
    let s := time i.log2
    100*s ≤ 393*i.log2 ∧ (orbit i s)^4 < i ∧
    (orbit (3*i+2) s)^4 < i ∧ (orbit (27*i+20) s)^4 < i := by
  simp only [Mer491.P,Mer491.triple,failAt,Bool.or_eq_false_iff,
    decide_eq_false_iff_not,Nat.not_le] at good
  exact ⟨clock _,power hi good.1.1,power hi good.1.2,power hi good.2⟩

end Mer492
