import Mer533

namespace Mer534
open TerrasClock Mer532


theorem departure {N U j : Nat} (inside : orbit U j ≤ 2*N)
    (out : 2*N < orbit U (j+1)) :
    orbit U j % 2 = 1 ∧ 4*N < 3*orbit U j := by
  rw [orbit_succ] at out
  have odd : orbit U j % 2 = 1 := by
    by_contra no
    have := shortcut_even (x:=orbit U j) (by omega)
    omega
  have := shortcut_odd odd
  exact ⟨odd, by omega⟩

theorem scaled {N U j T L : Nat} (inside : orbit U j ≤ 2*N)
    (out : 2*N < orbit U (j+1)) (last : orbit U (j+T) ≤ 2*N)
    (cnt : L ≤ oddCount (orbit U j) T) : 4*3^L < 3*2^(T+1) := by
  have gap := (departure inside out).2
  rw [orbit_add] at last
  have book : 3^L * orbit U j ≤ 2^T*(2*N) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ last)
    rw [exact_book]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) cnt))
      (Nat.le_add_right _ _)
  have strict : 4*3^L*N < 3*2^(T+1)*N := by
    calc
      _ = 3^L*(4*N) := by ac_rfl
      _ < 3^L*(3*orbit U j) := Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide))
      _ = 3*(3^L*orbit U j) := by ac_rfl
      _ ≤ 3*(2^T*(2*N)) := Nat.mul_le_mul_left _ book
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  by_contra no
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_right N (Nat.le_of_not_gt no)) strict


theorem error (U t : Nat) :
    additive U t + 3^oddCount U t ≤ 3^oddCount U t * 2^t := by
  induction t with
  | zero => simp [additive,oddCount]
  | succ t ih =>
    have p : 2^t ≤ 3^oddCount U t * 2^t :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [additive,oddCount,Nat.pow_succ 2]
    split
    · rw [Nat.pow_succ 3,Nat.mul_right_comm (3^_) 3, ←Nat.mul_assoc (3^_) (2^t) 2]
      omega
    · rw [Nat.add_zero,←Nat.mul_assoc]
      omega

theorem affine (U t : Nat) :
    2^t * orbit U t ≤ 3^oddCount U t * (U+2^t-1) := by
  have pos : 0<2^t := Nat.pow_pos (by decide)
  have := error U t
  rw [exact_book,Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  omega

theorem localCount {N U t : Nat} (hn : 2048≤N) (hi : U≤2*N)
    (lo : N≤orbit U t) (ok : t=3 ∨ t=6) : need t ≤ oddCount U t := by
  by_contra no
  have low := Nat.mul_le_mul_left (2^t) lo
  have bound : 2^t*N ≤ 3^(need t-1)*(U+2^t-1) :=
    Nat.le_trans low (Nat.le_trans (affine U t)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
  rcases ok with rfl|rfl <;> simp only [need, if_true, if_false, show (6:Nat) ≠ 3 by decide] at bound <;> omega

def Visits (N U : Nat) : Nat → List Nat → Prop
  | j, [] => N≤orbit U j ∧ orbit U j≤2*N
  | j, t::ts => (N≤orbit U j ∧ orbit U j≤2*N) ∧ Visits N U (j+t) ts

theorem start {N U j : Nat} {ts : List Nat} (v : Visits N U j ts) :
    N≤orbit U j ∧ orbit U j≤2*N := by
  cases ts with
  | nil => exact v
  | cons _ _ => exact v.1

theorem chain {N U j : Nat} {ts : List Nat} (hn : 2048≤N)
    (v : Visits N U j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) :
    (ts.map need).sum ≤ oddCount (orbit U j) ts.sum ∧ orbit U (j+ts.sum) ≤ 2*N := by
  induction ts generalizing j with
  | nil => exact ⟨Nat.zero_le _, (start v).2⟩
  | cons t ts ih =>
    have lo := (start v.2).1
    rw [orbit_add] at lo
    have head := localCount hn v.1.2 lo (ok t (by simp))
    have tail := ih v.2 (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons,oddCount_add,←orbit_add,List.map_cons,List.sum_cons,←Nat.add_assoc]
    exact ⟨Nat.add_le_add head tail.1, tail.2⟩

theorem external {N U j : Nat} {ts : List Nat} (hn : 2048≤N)
    (v : Visits N U j ts) (out : 2*N < orbit U (j+1))
    (ok : ∀ t ∈ ts, t=3 ∨ t=6) : ts.sum≤9 := by
  obtain ⟨cnt,last⟩ := chain hn v ok
  have rate := mixRate ok
  have := Mer533.cutoff (scaled (start v).2 out last cnt) rate
  omega

theorem witness :
    Visits 2250 3067 0 [3,3,3] ∧ 2*2250 < orbit 3067 1 ∧
    (List.range 10).map (orbit 3067) =
      [3067,4601,6902,3451,5177,7766,3883,5825,8738,4369] := by
  simp only [Visits]
  decide

end Mer534
