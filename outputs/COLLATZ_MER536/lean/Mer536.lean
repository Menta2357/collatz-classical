import Mer535

namespace Mer536
open TerrasClock Mer534 Mer532
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def check (u t : Nat) : Bool :=
  decide (3 ≤ u ∧ 3 ≤ orbit u t ∧ u ≤ 2*orbit u t ∧ orbit u t ≤ 2*u →
    need t ≤ oddCount u t)

theorem small : (List.range 341).all (fun u => check u 3 && check u 6) = true := by
  decide +kernel

theorem lower {N U t : Nat} (hn : 3≤N) (first : N≤U ∧ U≤2*N)
    (last : N≤orbit U t ∧ orbit U t≤2*N) (ok : t=3 ∨ t=6) :
    need t ≤ oddCount U t := by
  by_cases big : 171≤N
  · by_contra no
    have low := Nat.mul_le_mul_left (2^t) last.1
    have bound : 2^t*N ≤ 3^(need t-1)*(U+2^t-1) :=
      Nat.le_trans low (Nat.le_trans (Mer534.affine U t)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
    rcases ok with rfl|rfl <;> simp only [need, if_true, if_false, show (6:Nat) ≠ 3 by decide] at bound <;> omega
  · have row := List.all_eq_true.mp small U (List.mem_range.mpr (by omega))
    have valid : check U t = true := by
      rcases ok with rfl|rfl
      · exact (Bool.and_eq_true_iff.mp row).1
      · exact (Bool.and_eq_true_iff.mp row).2
    exact (of_decide_eq_true valid) (by omega)

theorem accumulate {N U j : Nat} {ts : List Nat} (hn : 3≤N)
    (v : Visits N U j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) :
    (ts.map need).sum ≤ oddCount (orbit U j) ts.sum ∧ orbit U (j+ts.sum) ≤ 2*N := by
  induction ts generalizing j with
  | nil => exact ⟨Nat.zero_le _, (Mer534.start v).2⟩
  | cons t ts ih =>
    have last := Mer534.start v.2
    rw [orbit_add] at last
    have head := lower hn v.1 last (ok t (by simp))
    have tail := ih v.2 (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons,oddCount_add,←orbit_add,List.map_cons,List.sum_cons,←Nat.add_assoc]
    exact ⟨Nat.add_le_add head tail.1, tail.2⟩

theorem bounds {N U j : Nat} {ts : List Nat} (hn : 3≤N)
    (v : Visits N U j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) :
    ts.sum≤15 ∧ (2*N<orbit U (j+1) → ts.sum≤9) := by
  obtain ⟨cnt,last⟩ := Mer536.accumulate hn v ok
  have rate := mixRate ok
  have first := Mer534.start v
  constructor
  · have cap := Mer535.cap (by omega : 0<N) first.1 last cnt
    have := Mer532.limit cap (Nat.le_of_eq rate)
    omega
  · intro out
    have := Mer533.cutoff (Mer534.scaled first.2 out last cnt) rate
    omega

theorem repeatTwo (n : Nat) {j : Nat} (h : orbit 2 j = 2) :
    Visits 2 2 j (List.replicate n 6) := by
  induction n generalizing j with
  | zero =>
    change 2≤orbit 2 j ∧ orbit 2 j≤4
    omega
  | succ n ih =>
    rw [List.replicate_succ,Visits]
    refine ⟨by omega, ih ?_⟩
    rw [orbit_add,h]
    decide

theorem counterexample :
    Visits 2 2 0 [6,6,6] ∧ 15 < ([6,6,6] : List Nat).sum ∧ orbit 2 1 ≤ 4 :=
  ⟨repeatTwo 3 rfl, by decide, by decide⟩

end Mer536
