import NexoRest51
namespace NexoPrice52
open K2Origin112 NexoRest51 K2Period
open P53Balance (newRank NewDown weights522)
open NexoMatch42 (row)
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 8192
set_option maxRecDepth 32768
def valid (n : Nat) := decide (9*(row n).1*2^(99+1645)<NexoMatch42.C ∧
  (9*((row n).2+1)*2^1645+7)*2^99<NexoMatch42.D)
theorem allOK : leftRows.all valid = true := by decide +kernel
theorem rowsDown (i z n : Nat) (root : Root i z) (hn : n ∈ leftRows) :
    NewDown i (NexoMatch42.label NexoBase43.v n z) := by
  have h := List.all_eq_true.mp allOK n hn
  simp only [valid,decide_eq_true_eq] at h
  exact K2Cone108.cost n h.1 h.2 z i root
theorem alg (i a b u P R : Nat) (base:(9*i+7)*2^99=P*u+R)
    (lo :9*a*2^(99+529)<P) (hi:(9*(b+1)*2^529+7)*2^99<R) : NewDown i (a*u+b) := by
  have mul := Nat.mul_le_mul_right u (Nat.le_of_lt lo)
  rw [Nat.mul_right_comm (9*a) (2^(99+529)) u, Nat.mul_assoc 9 a u] at mul
  have ub : newRank (a*u+b) ≤ 2^512*(2*(a*u+b)+1) := Nat.mul_le_mul_right _ (K2Band.cap _)
  have lb : 1*(2*i+1) ≤ newRank i :=
    Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  unfold NewDown
  omega
theorem jDown (i z : Nat) (root : Root i z) : NewDown i (NexoCorridor50.J z) := by
  have h : (9*i+7)*2^99=NexoMatch42.C*NexoBase43.v z+NexoMatch42.D := by
    unfold Root at root
    rw [root,←Nat.pow_add,←NexoBase43.base]
    congr 1
    unfold K2Period.exp
    have hb : m0≥5335 := by decide +kernel
    omega
  exact alg i NexoCorridor50.ja NexoCorridor50.jb (NexoBase43.v z) _ _ h
    (by decide +kernel) (by decide +kernel)
end NexoPrice52
