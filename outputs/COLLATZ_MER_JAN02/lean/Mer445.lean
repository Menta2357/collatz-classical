import Mer444

namespace Mer445
open TerrasClock Mer444

def cost (c0 c1 : Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost c0 c1 z n +
      (if orbit z n % 2 = 0 then c0 else c1) (orbit z (n+1))

variable {B K m : Nat} {p0 p1 c0 c1 : Nat → Nat}

def Priced (B K : Nat) (p0 p1 c0 c1 : Nat → Nat) (z n : Nat) : Prop :=
  ∀ t < n, B^K ≤
    ((if orbit z t % 2 = 0 then p0 else p1) (orbit z (t+1)))^K *
    2^((if orbit z t % 2 = 0 then c0 else c1) (orbit z (t+1)))

theorem route {z n : Nat} (ok : Priced B K p0 p1 c0 c1 z n) :
    (B^n)^K ≤ weight p0 p1 z n ^ K * 2^cost c0 c1 z n := by
  induction n with
  | zero => simp [cost,weight]
  | succ n ih =>
    have prev := ih (fun t ht => ok t (by omega))
    rw [Nat.pow_succ B, Nat.mul_pow, weight, cost, Nat.mul_pow, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul prev (ok n (by omega))) (by
      apply Nat.le_of_eq
      ac_rfl)

theorem scale {z n : Nat} (pos : 0<K) (ok : Priced B K p0 p1 c0 c1 z n)
    (cap : cost c0 c1 z n ≤ K*m) :
    B^n ≤ weight p0 p1 z n * 2^m := by
  have bound : (B^n)^K ≤ (weight p0 p1 z n * 2^m)^K := by
    rw [Nat.mul_pow,← Nat.pow_mul 2,Nat.mul_comm m K]
    exact Nat.le_trans (route ok) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) cap))
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge bound (Nat.pow_lt_pow_left h (Nat.ne_of_gt pos)))

theorem scaledMass (pos : 0<K) (n : Nat) (xs : List Nat)
    (ok : ∀ z ∈ xs, Priced B K p0 p1 c0 c1 z n)
    (cap : ∀ z ∈ xs, cost c0 c1 z n ≤ K*m) :
    B^n*xs.length ≤ mass p0 p1 n xs * 2^m := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih =>
    have hz := scale pos (ok z (by simp)) (cap z (by simp))
    have tail := ih (fun w hw => ok w (by simp [hw])) (fun w hw => cap w (by simp [hw]))
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    change _ ≤ (weight p0 p1 z n + mass p0 p1 n zs) * 2^m
    rw [Nat.add_mul]
    exact Nat.add_le_add hz tail

theorem localBound (bp : 0<B) (pos : 0<K) (budget : ∀ y, p0 y+p1 y ≤ B)
    (n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y)
    (ok : ∀ z ∈ xs, Priced B K p0 p1 c0 c1 z n)
    (cap : ∀ z ∈ xs, cost c0 c1 z n ≤ K*m) :
    xs.length ≤ 2^m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<B^n from Nat.pow_pos bp)
  exact Nat.le_trans (scaledMass pos n xs ok cap)
    (Nat.mul_le_mul_right _ (kraft budget n y xs nd hits))

theorem globalPrice (even : ∀ y, B^K ≤ (p0 y)^K * 2^(c0 y))
    (odd : ∀ y, B^K ≤ (p1 y)^K * 2^(c1 y)) (z n : Nat) :
    Priced B K p0 p1 c0 c1 z n := by
  intro t _
  split
  · exact even _
  · exact odd _

theorem multiplicity (bp : 0<B) (pos : 0<K) (budget : ∀ y, p0 y+p1 y ≤ B)
    (even : ∀ y, B^K ≤ (p0 y)^K * 2^(c0 y))
    (odd : ∀ y, B^K ≤ (p1 y)^K * 2^(c1 y))
    (n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y)
    (cap : ∀ z ∈ xs, cost c0 c1 z n ≤ K*m) :
    xs.length ≤ 2^m :=
  localBound bp pos budget n y xs nd hits (fun z _ => globalPrice even odd z n) cap

end Mer445
