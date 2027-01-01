import Mer457

namespace Mer458
open Mer447 Mer449 Mer457

def below (n k : Nat) := total n (fun w => if (readWord w).q < k then 1 else 0)

theorem pascal (n k : Nat) :
    below (n+1) (k+1) = below n (k+1) + below n k := by
  let f := fun w => if (readWord w).q < k+1 then 1 else 0
  let g := fun w => if (readWord w).q < k then 1 else 0
  have term (w : Word) : total 1 (fun v => f (w++v)) = f w + g w := by
    simp [total,words,f,g,readWord,List.foldl_append,push]
  have aux (ws : List Word) :
      (ws.map (fun w => total 1 (fun v => f (w++v)))).sum =
        (ws.map f).sum + (ws.map g).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      rw [List.map_cons,List.sum_cons,term w,ih,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons]
      omega
  unfold below
  rw [splitWord n 1]
  exact aux (words n)

theorem zero (n : Nat) : below n 0 = 0 := by
  simp [below,constTotal]

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def next (r : Row) : Row :=
  ⟨r.a,r.b+r.a,r.c+r.b,r.d+r.c,r.e+r.d,r.f+r.e,r.g+r.f,r.h+r.g⟩

def row : Nat → Row
  | 0 => ⟨1,1,1,1,1,1,1,1⟩
  | n+1 => next (row n)

theorem tracksRow (n : Nat) :
    row n = ⟨below n 1,below n 2,below n 3,below n 4,
      below n 5,below n 6,below n 7,below n 8⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row,ih,pascal n 0,pascal n 1,pascal n 2,pascal n 3,pascal n 4,
      pascal n 5,pascal n 6,pascal n 7,zero]
    rfl

theorem few48 : few 48 = 87825941 := by
  have eq : (row 48).h = 87825941 := by decide
  rw [tracksRow] at eq
  exact eq

theorem averageLimit {F0 F1 : Nat} (good : Mer455.Good 6561 F0 F1)
    (bound : central F0 F1 ≤ 16888228801348608) :
    ∃ l : Mer452.Labels, Mer456.Aligned 6560 F0 F1 l ∧
      (alphabet (cost (Mer452.table l)) 48).sum ≤ 60*2^48 := by
  obtain ⟨l,hl,_,h⟩ := joint good
  rw [few48] at h
  exact ⟨l,hl,Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right bound _) (by decide))⟩

theorem average {F0 F1 : Nat} (good : Mer455.Good 6561 F0 F1)
    (bound : central F0 F1 ≤ 16877137524839997) :
    ∃ l : Mer452.Labels, Mer456.Aligned 6560 F0 F1 l ∧
      (alphabet (cost (Mer452.table l)) 48).sum ≤ 60*2^48 :=
  averageLimit good (Nat.le_trans bound (by decide))

end Mer458
