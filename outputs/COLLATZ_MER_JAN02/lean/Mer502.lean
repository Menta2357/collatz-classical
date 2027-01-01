import Mer501
import Mer492

namespace Mer502
open TerrasClock Mer501 Mer472

theorem jump {k j : Nat} (pos : 0<j) (le : j≤k+2) : v j ≤ v k+1 := by
  have cmp : 32^n j < 32^(n k+1+1) := by
    apply Nat.lt_of_le_of_lt (lower pos)
    rw [Nat.pow_succ 32 (n k+1)]
    have := upper k
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp cmp
  unfold v
  omega

theorem small (k : Nat) : v k ≤ k := by
  induction k with
  | zero => simp [v,n,Nat.log2]
  | succ k ih =>
    have := jump (k:=k) (j:=k+1) (by omega) (by omega)
    omega

theorem finite (N : Nat) : first P N * 2^v N.log2 ≤ 4*N := by
  apply Mer492.window v small (fun k => jump (by omega) (by omega))
    (fun k => jump (by omega) (by omega)) P 1 _ N
  intro k
  simpa using octave k

theorem density (m N : Nat) (hn : 2^(32^(m+40)) ≤ N) :
    first P N * 2^m ≤ N := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hn
  have lo := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr hn
  have cmp := (Nat.pow_lt_pow_iff_right (by decide : 1<32)).mp
    (Nat.lt_of_le_of_lt lo (upper N.log2))
  have up : m+2 ≤ v N.log2 := by unfold v; omega
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0<2^2)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.mul_comm N]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) up)) (finite N)

def time (k : Nat) := Mer498.time (n k) k
def bits (k z : Nat) := (orbit z (time k)).log2+1

theorem arm {k z : Nat} (hn : 38≤n k) (lo : 2^k≤z) (hi : z<2^(k+6))
    (good : f k z=false) : 2^n k * bits k z ≤ 2*k := by
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) lo
  have l := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr lo
  have u := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr hi
  have hb := budget hn
  have hr : 1≤32*n k := by omega
  have g := Mer500.height hr hb pos l (by omega) good
  have room := (Mer499.limits hr hb).2.1
  have := Nat.pow_le_pow_left (by decide : 2≤3) (n k)
  unfold bits time
  rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_assoc,Nat.mul_assoc] at g
  omega

theorem terminal {i : Nat} (pos : 0<i) (hn : 38≤n i.log2) (good : P i=false) :
    let k := i.log2
    6*time k ≤ 29*k ∧ 2^n k * bits k i ≤ 2*k ∧
      2^n k * bits k (3*i+2) ≤ 2*k ∧ 2^n k * bits k (27*i+20) ≤ 2*k := by
  have l := Nat.log2_self_le (Nat.ne_of_gt pos)
  have u := Nat.lt_log2_self (n:=i)
  rw [Nat.pow_succ] at u
  have cap : 27*i+20<2^(i.log2+6) := by rw [Nat.pow_add]; omega
  simp only [P,Mer491.triple,Bool.or_eq_false_iff] at good
  have c := Mer498.clock (n i.log2) i.log2
  exact ⟨Nat.le_trans (Nat.le_add_right ..) c,arm hn l (by omega) good.1.1,
    arm hn (by omega) (by omega) good.1.2,arm hn (by omega) cap good.2⟩

end Mer502
