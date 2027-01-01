import Mer529

namespace Mer531
open TerrasClock Mer389

def Visits (N : Nat) : Nat → List Nat → Prop
  | j, [] => orbit N j ≤ 2*N
  | j, t::ts => orbit N j ≤ 2*N ∧ Visits N (j+t) ts

theorem start {N j : Nat} {ts : List Nat} (v : Visits N j ts) :
    orbit N j ≤ 2*N := by
  cases ts with
  | nil => exact v
  | cons _ _ => exact v.1

theorem ceiling {N j t q : Nat} (least : Least N)
    (last : orbit N (j+t) ≤ 2*N) (cap : 2^(t+1)<3^(q+1)) :
    oddCount (orbit N j) t ≤ q := by
  apply Nat.le_of_not_gt
  intro many
  have coeff := Nat.pow_le_pow_right (by decide : 0<3) many
  have bound := Nat.mul_le_mul coeff (Mer507.stays least j)
  rw [orbit_add] at last
  have contra : 2^t * orbit (orbit N j) t < 3^(q+1)*N := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ last)
    rw [←Nat.mul_assoc,←Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_right cap least.pos
  rw [exact_book] at contra
  exact Nat.not_lt_of_ge (Nat.le_trans bound (Nat.le_add_right _ _)) contra

theorem total {N j : Nat} {ts : List Nat} (least : Least N)
    (v : Visits N j ts) (q : Nat → Nat)
    (cap : ∀ t ∈ ts, 2^(t+1)<3^(q t+1)) :
    oddCount (orbit N j) ts.sum ≤ (ts.map q).sum := by
  induction ts generalizing j with
  | nil => simp [oddCount]
  | cons t ts ih =>
    rw [List.sum_cons,oddCount_add,←orbit_add,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (ceiling least (start v.2) (cap t (by simp)))
      (ih v.2 (fun u hu => cap u (List.mem_cons_of_mem _ hu)))

theorem chain {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (q : Nat → Nat)
    (cap : ∀ t ∈ ts, 2^(t+1)<3^(q t+1)) :
    41*ts.sum ≤ 65*(ts.map q).sum + 41 := by
  have := Mer529.window (r:=1) least hn (start v) ts.sum
  have upper := total least v q cap
  omega

theorem charge {ts : List Nat} {d : Nat} (q : Nat → Nat)
    (cost : ∀ t ∈ ts, 65*q t+d≤41*t) :
    65*(ts.map q).sum + ts.length*d ≤ 41*ts.sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have a := cost t (by simp)
    have b := ih (fun u hu => cost u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul ts.length d,List.sum_cons]
    omega

theorem budget {N j d : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (q : Nat → Nat)
    (cap : ∀ t ∈ ts, 2^(t+1)<3^(q t+1))
    (cost : ∀ t ∈ ts, 65*q t+d≤41*t) : ts.length*d ≤ 41 := by
  have a := chain least hn v q cap
  have b := charge q cost
  omega

def price (t : Nat) := if t=2 then 1 else if t=10 then 6 else if t=18 then 11 else 13

theorem mixed {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (allowed : ∀ t ∈ ts, t=2 ∨ t=10 ∨ t=18 ∨ t=21) :
    ts.length ≤ 2 := by
  have rows : ∀ t ∈ ts, 2^(t+1)<3^(price t+1) ∧ 65*price t+16≤41*t := by
    intro t ht
    rcases allowed t ht with rfl|rfl|rfl|rfl <;> decide
  have := budget (d:=16) least hn v price (fun t ht => (rows t ht).1)
    (fun t ht => (rows t ht).2)
  omega

end Mer531
