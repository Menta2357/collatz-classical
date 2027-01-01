import Mer532

namespace Mer533
open TerrasClock Mer389 Mer531 Mer532

theorem departure {N j : Nat} (inside : orbit N j ≤ 2*N)
    (out : 2*N < orbit N (j+1)) :
    orbit N j % 2 = 1 ∧ 4*N < 3*orbit N j := by
  rw [orbit_succ] at out
  have odd : orbit N j % 2 = 1 := by
    by_contra no
    have := shortcut_even (x:=orbit N j) (by omega)
    omega
  have := shortcut_odd odd
  exact ⟨odd, by omega⟩

theorem scaled {N j T L : Nat} (inside : orbit N j ≤ 2*N)
    (out : 2*N < orbit N (j+1)) (last : orbit N (j+T) ≤ 2*N)
    (cnt : L ≤ oddCount (orbit N j) T) : 4*3^L < 3*2^(T+1) := by
  have gap := (departure inside out).2
  rw [orbit_add] at last
  have book : 3^L * orbit N j ≤ 2^T*(2*N) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ last)
    rw [exact_book]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) cnt))
      (Nat.le_add_right _ _)
  have strict : 4*3^L*N < 3*2^(T+1)*N := by
    calc
      _ = 3^L*(4*N) := by ac_rfl
      _ < 3^L*(3*orbit N j) := Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide))
      _ = 3*(3^L*orbit N j) := by ac_rfl
      _ ≤ 3*(2^T*(2*N)) := Nat.mul_le_mul_left _ book
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  by_contra no
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_right N (Nat.le_of_not_gt no)) strict

theorem dualExit {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (out : 2*N < orbit N (j+1))
    (l : Nat → Nat) (lo : ∀ t ∈ ts, Lower t (l t)) :
    4*3^(ts.map l).sum < 3*2^(ts.sum+1) := by
  obtain ⟨cnt,last⟩ := accumulate least hn v l lo
  exact scaled (start v) out last cnt

theorem cutoff {T L : Nat} (cap : 4*3^L < 3*2^(T+1)) (rate : 2*T=3*L) :
    T < 12 := by
  by_contra long
  let n := (T-12)/3
  have ht : T+1=13+3*n := by unfold n; omega
  have hl : L=8+2*n := by unfold n; omega
  rw [ht,hl,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,
    ←Nat.mul_assoc,←Nat.mul_assoc] at cap
  exact Nat.not_lt_of_ge (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_left (by decide : 2^3≤3^2) n)) cap

theorem mixedExit {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (out : 2*N < orbit N (j+1))
    (ok : ∀ t ∈ ts, t=3 ∨ t=6) : ts.sum<12 := by
  have lo : ∀ t ∈ ts, Lower t (need t) := by
    intro t ht
    right
    rcases ok t ht with rfl|rfl <;> decide
  exact cutoff (dualExit least hn v out need lo) (mixRate ok)

theorem four {N j : Nat} (inside : orbit N j ≤ 2*N)
    (out : 2*N < orbit N (j+1)) (last : orbit N (j+4) ≤ 2*N) :
    oddCount (orbit N j) 4 < 3 := by
  apply Nat.lt_of_not_ge
  intro cnt
  exact (by decide : ¬ 4*3^3 < 3*2^(4+1)) (scaled inside out last cnt)

end Mer533
