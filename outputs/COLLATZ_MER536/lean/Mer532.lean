import Mer531

namespace Mer532
open TerrasClock Mer389 Mer531

def Lower (t l : Nat) : Prop := l=0 ∨ 65*(l-1)+41<41*t

theorem accumulate {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (l : Nat → Nat) (lo : ∀ t ∈ ts, Lower t (l t)) :
    (ts.map l).sum ≤ oddCount (orbit N j) ts.sum ∧ orbit N (j+ts.sum) ≤ 2*N := by
  induction ts generalizing j with
  | nil => exact ⟨Nat.zero_le _, start v⟩
  | cons t ts ih =>
    have head : l t ≤ oddCount (orbit N j) t := by
      have := Mer529.window (r:=1) least hn (start v) t
      have low := lo t (by simp)
      unfold Lower at low
      omega
    have tail := ih v.2 (fun u hu => lo u (List.mem_cons_of_mem _ hu))
    rw [List.sum_cons,oddCount_add,←orbit_add,List.map_cons,List.sum_cons,←Nat.add_assoc]
    exact ⟨Nat.add_le_add head tail.1, tail.2⟩

theorem dual {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (l : Nat → Nat) (lo : ∀ t ∈ ts, Lower t (l t)) :
    3^(ts.map l).sum ≤ 2^(ts.sum+1) := by
  obtain ⟨cnt,last⟩ := accumulate least hn v l lo
  rw [orbit_add] at last
  apply Nat.le_of_mul_le_mul_right _ least.pos
  calc
    _ ≤ 3^oddCount (orbit N j) ts.sum * orbit N j :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) cnt) (Mer507.stays least j)
    _ ≤ 2^ts.sum * orbit (orbit N j) ts.sum := by
      rw [exact_book]
      exact Nat.le_add_right _ _
    _ ≤ 2^ts.sum * (2*N) := Nat.mul_le_mul_left _ last
    _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem limit {T L : Nat} (cap : 3^L≤2^(T+1)) (rate : 2*T≤3*L) : T<18 := by
  apply Nat.lt_of_not_ge
  intro long
  have cmp : 2^(19*L)<2^((T+1)*12) := by
    calc
      _ = (2^19)^L := Nat.pow_mul _ _ _
      _ < (3^12)^L := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = (3^L)^12 := by rw [←Nat.pow_mul,Nat.mul_comm 12,Nat.pow_mul]
      _ ≤ (2^(T+1))^12 := Nat.pow_le_pow_left cap _
      _ = _ := (Nat.pow_mul _ _ _).symm
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
  omega

def need (t : Nat) := if t=3 then 2 else 4

theorem mixRate {ts : List Nat} (ok : ∀ t ∈ ts, t=3 ∨ t=6) :
    2*ts.sum=3*(ts.map need).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    have head : 2*t=3*need t := by
      rcases ok t (by simp) with rfl|rfl <;> decide
    rw [List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_add 3,head,tail]

theorem mixed36 {N j : Nat} {ts : List Nat} (least : Least N) (hn : 2048≤N)
    (v : Visits N j ts) (ok : ∀ t ∈ ts, t=3 ∨ t=6) : ts.sum<18 := by
  have lo : ∀ t ∈ ts, Lower t (need t) := by
    intro t ht
    right
    rcases ok t ht with rfl|rfl <;> decide
  exact limit (dual least hn v need lo) (Nat.le_of_eq (mixRate ok))

theorem red559 {N j : Nat} (least : Least N) (hn : 2048≤N) :
    ¬ Visits N j [3,6,3,6] := by
  intro v
  have small := mixed36 least hn v (by simp)
  exact (by decide : ¬ ( [3,6,3,6] : List Nat).sum<18) small

end Mer532
