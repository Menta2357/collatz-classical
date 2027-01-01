import Mer481
namespace Mer482
open TerrasClock Mer422 Mer481 Mer465

def low (t a i : Nat) := decide (Q t < t-oddCount (a+i) t)
def outside (t q : Nat) := decide (501*t<1000*q ∨ 501*t<1000*(t-q))
def bad (t x : Nat) := outside t (oddCount x t)

theorem reflect (t a : Nat) :
    count (2^t) (low t a) = count (2^t) (Mer469.high t a 1) := by
  have eq := mirror t a 1 a 1 (fun s => if Q t<t-s then 1 else 0)
    (fun s => if Q t<s then 1 else 0) (by decide) (by decide)
    (by intro i j h; dsimp only; rw [show t-i=j by omega])
  rw [asTotal,asTotal]
  simpa only [low,Mer469.high,decide_eq_true_eq,tally,Nat.one_mul] using eq

theorem lower (h t a : Nat) (le : t≤h) :
    1001^(t/1000)*count (2^h) (low t a) ≤ 999^(t/1000)*2^h := by
  let P := fun i => low t (a+i)
  have eq : P 0=low t a := by simp [P]
  have size : 2^h=2^t*2^(h-t) := by rw [← Nat.pow_add,Nat.add_sub_of_le le]
  rw [size,← eq]
  apply Mer463.blocks P
  · intro i j u
    simp [P,low,Nat.add_assoc]
  · intro i
    unfold P
    rw [reflect]
    exact Mer469.block _ _ _ (by decide)

theorem length (h : Nat) (P : Nat → Bool) :
    (band P h).length=count (2^h) (fun i => P (2^h+i)) := by
  have aux (a n : Nat) :
      ((List.range' a n).filter P).length=count n (fun i => P (a+i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_1_concat,List.filter_append,List.length_append,ih]
      unfold count
      rw [List.range_succ,List.filter_append,List.length_append]
      cases hp : P (a+n) <;> simp [List.filter_cons,hp]
  exact aux _ _

theorem tails (h t : Nat) (le : t≤h) :
    1001^(t/1000)*(band (bad t) h).length ≤ 2*999^(t/1000)*2^h := by
  have hi := Mer469.tail t (h-t) (2^h) 1 (by decide)
  rw [Nat.add_sub_of_le le] at hi
  have incl := Mer462.union (2^h) (fun i => bad t (2^h+i)) (Mer469.high t (2^h) 1)
    (low t (2^h)) (by
      intro i
      simp only [bad,outside,Mer469.high,low,Nat.one_mul,decide_eq_true_eq,Q]
      omega)
  rw [length]
  apply Nat.le_trans (Nat.mul_le_mul_left _ incl)
  rw [Nat.mul_add,Nat.two_mul,Nat.add_mul]
  exact Nat.add_le_add hi (lower h t (2^h) le)

set_option exponentiation.threshold 400 in
theorem rate (m r : Nat) (hr : 350*r≤m) :
    2^r*999^m ≤ 1001^m := by
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le hr
  rw [e,Nat.pow_add,Nat.pow_add 1001,Nat.pow_mul,Nat.pow_mul 1001,
    ← Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem dyadic (h t r : Nat) (le : t≤h) (hr : 350*r≤t/1000) :
    2^r*(band (bad t) h).length ≤ 2*2^h := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<999^(t/1000) from Nat.pow_pos (by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm _ (2^r),← Nat.mul_assoc,Nat.mul_comm _ 2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (rate _ _ hr)) (tails h t le)

end Mer482
