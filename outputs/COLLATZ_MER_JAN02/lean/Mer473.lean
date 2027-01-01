import Mer472

namespace Mer473
open TerrasClock Mer422 Mer470 Mer471 Mer472

def Success (i : Nat) : Prop :=
  let k := i.log2
  let s := time k
  0<i ∧ 100*s ≤ 179*k ∧ orbit i s < 2^(63*k/80) ∧
    orbit (3*i+2) s < 2^(63*k/80) ∧ orbit (27*i+20) s < 2^(63*k/80)

instance (i : Nat) : Decidable (Success i) := by unfold Success; infer_instance

def bad (i : Nat) := decide (¬Success i)

theorem localBound (k : Nat) : layer bad k * 2^v k ≤ 315*2^k := by
  by_cases hk : k<47
  · have card : layer bad k ≤ 2^k := by
      simpa [layer,count] using List.length_filter_le (fun j => bad (2^k+j)) (List.range (2^k))
    rw [show v k=0 by unfold v; omega,Nat.pow_zero,Nat.mul_one]
    omega
  have clock : 100*time k ≤ 179*k := by
    unfold time Mer466.u Mer463.clock Mer463.index
    omega
  let P := fun j => bad (2^k+j)
  let R := fun j => fails k (2^k+j)
  have incl (j : Nat) (hj : j<2^k) (hit : P j=true) :
      pair k j=true ∨ R j=true := by
    have pos : 0<2^k := Nat.pow_pos (by decide)
    have neg : ¬Success (2^k+j) := of_decide_eq_true hit
    unfold Success at neg
    rw [level k j hj] at neg
    simp only [pair,R,fails,Bool.or_eq_true,decide_eq_true_eq,Mer468.goal]
    dsimp only at neg
    omega
  have sub := Mer466.mono (2^k) P (fun j => pair k j || R j)
    (fun j hj h => Bool.or_eq_true_iff.mpr (incl j hj h))
  have join := Mer462.union (2^k) (fun j => pair k j || R j) (pair k) R
    (by intro j h; exact Bool.or_eq_true_iff.mp h)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans sub join))
  rw [Nat.add_mul,show 315=210+105 by decide,Nat.add_mul]
  exact Nat.add_le_add (Mer471.octave k).1 (Mer471.octave k).2

theorem finite (N : Nat) : first bad N * 2^v N.log2 ≤ 1260*N :=
  window bad 315 localBound N

theorem density (m N : Nat) (hn : 2^(40000000*(m+11)) ≤ N) :
    first bad N * 2^m ≤ N := by
  have pn : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have lo := (Nat.le_log2 (Nat.ne_of_gt pn)).mpr hn
  have up : m+11 ≤ v N.log2 := by unfold v; omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2^11)
  rw [Nat.mul_assoc,← Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) up))
  exact Nat.le_trans (finite N) (by rw [Nat.mul_comm N]; exact Nat.mul_le_mul_right _ (by decide))

theorem power {i w : Nat} (hi : 0<i) (h : w < 2^(63*i.log2/80)) :
    w^80 < i^63 := by
  calc
    _ < (2^(63*i.log2/80))^80 := Nat.pow_lt_pow_left h (by decide)
    _ ≤ 2^(i.log2*63) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt hi)) _

theorem terminal {i : Nat} (h : Success i) :
    let s := time i.log2
    100*s ≤ 179*i.log2 ∧ (orbit i s)^80 < i^63 ∧
    (orbit (3*i+2) s)^80 < i^63 ∧ (orbit (27*i+20) s)^80 < i^63 := by
  obtain ⟨p,hc,hx,hy,hz⟩ := h
  exact ⟨hc,power p hx,power p hy,power p hz⟩

end Mer473
