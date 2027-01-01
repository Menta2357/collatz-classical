import Mer502

namespace Mer503
open TerrasClock Mer501 Mer502

theorem fifth {k b : Nat} (cap : 2^n k*b ≤ 2*k) : b^5 ≤ 4^5*k^4 := by
  have bound : k ≤ 32*(2^n k)^5 := by
    have a := upper k
    rw [Nat.pow_succ,Nat.mul_comm] at a
    rw [← Nat.pow_mul,Nat.mul_comm (n k),Nat.pow_mul]
    exact Nat.le_of_lt a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (by decide : 0<2)
    (n:=n k)) (n:=5))
  rw [← Nat.mul_pow]
  apply Nat.le_trans (Nat.pow_le_pow_left cap 5)
  rw [Nat.mul_pow,Nat.pow_succ k 4]
  calc
    _ ≤ 2^5*(k^4*(32*(2^n k)^5)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = _ := by
      rw [show 4^5=2^5*32 by decide]
      ac_rfl

theorem power {i z m : Nat} (pos : 0<i)
    (cap : 2^n i.log2*bits i.log2 z ≤ 2*i.log2)
    (hm : 1≤m) (fit : 2*m≤2^n i.log2) :
    (orbit z (time i.log2))^m < i := by
  have a := Nat.le_trans (Nat.mul_le_mul_right _ fit) cap
  rw [Nat.mul_assoc,Nat.mul_comm m] at a
  calc
    _ < (2^bits i.log2 z)^m := Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)
    _ ≤ 2^i.log2 := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ i := Nat.log2_self_le (Nat.ne_of_gt pos)

def Result (i : Nat) : Prop :=
  let k := i.log2
  let s := time k
  6*s ≤ 29*k ∧
  (∀ z, z=i ∨ z=3*i+2 ∨ z=27*i+20 → (bits k z)^5 ≤ 4^5*k^4) ∧
  ∀ m, 1≤m → 2*m≤2^n k →
    (orbit i s)^m<i ∧ (orbit (3*i+2) s)^m<i ∧ (orbit (27*i+20) s)^m<i

theorem terminal {i : Nat} (pos : 0<i) (hn : 38≤n i.log2) (good : P i=false) :
    Result i := by
  obtain ⟨clock,a,b,c⟩ := Mer502.terminal pos hn good
  refine ⟨clock,?_,fun _ hm fit =>
    ⟨power pos a hm fit,power pos b hm fit,power pos c hm fit⟩⟩
  intro z hz
  rcases hz with rfl|rfl|rfl
  · exact fifth a
  · exact fifth b
  · exact fifth c

theorem twice (m : Nat) : 2*m≤2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have := Nat.pow_pos (by decide : 0<2) (n:=m)
    omega

theorem fixed {m i : Nat} (hm : 1≤m) (large : 2^(32^(max 38 m)) ≤ i)
    (good : P i=false) :
    let s := time i.log2
    6*s≤29*i.log2 ∧ (orbit i s)^m<i ∧ (orbit (3*i+2) s)^m<i ∧
      (orbit (27*i+20) s)^m<i := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) large
  have lo := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr large
  have cmp := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp
    (Nat.lt_of_le_of_lt lo (upper i.log2))
  obtain ⟨clock,_,all⟩ := terminal pos (by omega) good
  exact ⟨clock,all m hm (Nat.le_trans (twice m) (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem package :
    (∀ a N : Nat, 2^(32^(a+40)) ≤ N → Mer472.first P N * 2^a ≤ N) ∧
    (∀ i : Nat, 0<i → 38≤n i.log2 → P i=false → Result i) :=
  ⟨Mer502.density,fun _ => terminal⟩

end Mer503
