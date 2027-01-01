import Mer471
namespace Mer472
open Mer422 Mer470 Mer471

def mass (k : Nat) := 2^(k-v k)
def acc : Nat → Nat
  | 0 => mass 0
  | k+1 => acc k + mass (k+1)

theorem sumBound (k : Nat) : acc k ≤ 4*mass k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | j+2 =>
      have prev := ih j (by omega)
      have a : mass (j+1) ≤ mass (j+2) :=
        Nat.pow_le_pow_right (by decide) (by unfold v; omega)
      have b : mass j*2 ≤ mass (j+2) := by
        unfold mass
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by unfold v; omega)
      rw [acc,acc,show j+1+1=j+2 by omega]
      omega

def first (P : Nat → Bool) (N : Nat) := count N (fun j => P (j+1))
def layer (P : Nat → Bool) (k : Nat) := count (2^k) (fun j => P (2^k+j))

theorem split (P : Nat → Bool) (k : Nat) :
    first P (2^(k+1)-1) = first P (2^k-1)+layer P k := by
  have pos : 0<2^k := Nat.pow_pos (by decide)
  unfold first layer
  rw [show 2^(k+1)-1=2^k-1+2^k by rw [Nat.pow_succ]; omega,Mer424.addCount]
  have eq : (fun i => P (2^k-1+i+1)) = (fun i => P (2^k+i)) := by
    funext i
    congr 1
    omega
  rw [eq]

theorem complete (P : Nat → Bool) (C : Nat)
    (h : ∀ k, layer P k * 2^v k ≤ C*2^k) (K : Nat) :
    first P (2^(K+1)-1) ≤ C*acc K := by
  have bound (k : Nat) : layer P k ≤ C*mass k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<2^v k from Nat.pow_pos (by decide))
    unfold mass
    rw [Nat.mul_assoc,← Nat.pow_add,show k-v k+v k=k by unfold v; omega]
    exact h k
  induction K with
  | zero =>
    rw [split,acc]
    simpa [first,count] using bound 0
  | succ k ih =>
    rw [split,acc,Nat.mul_add]
    exact Nat.add_le_add ih (bound _)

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
  have b := Nat.le_trans mono (Nat.le_trans (complete P C h K)
    (Nat.mul_le_mul_left C (sumBound K)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ b)
  change C*(4*mass K)*2^v K ≤ _
  unfold mass
  rw [← Nat.mul_assoc C,Nat.mul_assoc (C*4),← Nat.pow_add,
    show K-v K+v K=K by unfold v; omega]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le zero)

def both (i : Nat) := fails i.log2 (3*i+2) || fails i.log2 (27*i+20)
def direct (i : Nat) := fails i.log2 i

theorem level (k j : Nat) (hj : j<2^k) : (2^k+j).log2=k := by
  have p : 0<2^k := Nat.pow_pos (by decide)
  have nz : 2^k+j≠0 := by omega
  have lo : k ≤ (2^k+j).log2 := (Nat.le_log2 nz).mpr (by omega)
  have hi : (2^k+j).log2 < k+1 := (Nat.log2_lt nz).mpr (by rw [Nat.pow_succ]; omega)
  omega

theorem allN (N : Nat) :
    first both N * 2^v N.log2 ≤ 840*N ∧ first direct N * 2^v N.log2 ≤ 420*N := by
  constructor
  · apply window both 210 _ N
    intro k
    apply Nat.le_trans _ (Mer471.octave k).1
    apply Nat.mul_le_mul_right
    apply Mer466.mono
    intro j hj
    unfold both pair
    rw [level k j hj]
    exact id
  · apply window direct 105 _ N
    intro k
    apply Nat.le_trans _ (Mer471.octave k).2
    apply Nat.mul_le_mul_right
    apply Mer466.mono
    intro j hj
    unfold direct
    rw [level k j hj]
    exact id

end Mer472
