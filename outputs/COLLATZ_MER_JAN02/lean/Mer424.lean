import Mer422

namespace Mer424
open Mer422

theorem addCount (n m : Nat) (P : Nat → Bool) :
    count (n+m) P = count n P + count m (fun i => P (n+i)) := by
  simp only [asTotal]
  induction m with
  | zero => simp [total]
  | succ m ih => rw [← Nat.add_assoc, succ, ih, succ m, Nat.add_assoc]

theorem splitCount (n : Nat) (P : Nat → Bool) :
    count (2*n) P = count n (fun i => P (2*i)) + count n (fun i => P (2*i+1)) := by
  simp only [asTotal,splitSum]

def Dense (P : Nat → Bool) :=
  ∀ b : Nat, 7 ≤ count 128 (fun v => P (128*b+v))

theorem blocks {P : Nat → Bool} (h : Dense P) (n : Nat) :
    7*n ≤ count (128*n) P := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ 128, addCount]
    exact Nat.add_le_add ih (h n)

def cell (P : Nat → Bool) (i d v : Nat) := P (i%2^d+2^d*v)

@[simp] theorem cellZero (P : Nat → Bool) (i : Nat) : cell P i 0 = P := by
  funext v
  simp [cell,Nat.mod_one]

theorem cellChild (P : Nat → Bool) (i d r : Nat) (hr : r<2) :
    cell P (2*i+r) (d+1) = cell (fun j => P (2*j+r)) i d := by
  have bound := Nat.mod_lt i (show 0<2^d from Nat.pow_pos (by decide))
  have eq : (2*i+r)%2^(d+1)=2*(i%2^d)+r := by
    have div := congrArg (fun n => 2*n+r) (Nat.mod_add_div i (2^d)).symm
    change 2*i+r=2*(i%2^d+2^d*(i/2^d))+r at div
    rw [Nat.mul_add,← Nat.mul_assoc 2 (2^d),Nat.mul_comm 2 (2^d),
      Nat.add_right_comm _ _ r] at div
    rw [div,Nat.pow_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  funext v
  unfold cell
  rw [eq,Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
  congr 1
  omega

def Covers (k : Nat) (G H : Nat → Bool) :=
  ∀ i, i<2^k → G i=true → ∃ d, d≤k ∧ Dense (cell H i d)

theorem descend {k : Nat} {G H : Nat → Bool} (cover : Covers (k+1) G H)
    (miss : ¬ Dense H) (r : Nat) (hr : r<2) :
    Covers k (fun i => G (2*i+r)) (fun i => H (2*i+r)) := by
  intro i hi hg
  obtain ⟨d,hd,h⟩ := cover (2*i+r) (by rw [Nat.pow_succ]; omega) hg
  cases d with
  | zero => exact False.elim (miss (by simpa using h))
  | succ d =>
    rw [cellChild H i d r hr] at h
    exact ⟨d,by omega,h⟩

theorem adaptive {k : Nat} {G H : Nat → Bool} (cover : Covers k G H) :
    7*count (2^k) G ≤ count (2^(k+7)) H := by
  have root (j : Nat) (g h : Nat → Bool) (hit : Dense h) :
      7*count (2^j) g ≤ count (2^(j+7)) h := by
    have cap : count (2^j) g ≤ 2^j := by
      unfold count
      simpa using List.length_filter_le g (List.range (2^j))
    rw [Nat.pow_add,Nat.mul_comm (2^j)]
    exact Nat.le_trans (Nat.mul_le_mul_left 7 cap) (blocks hit (2^j))
  induction k generalizing G H with
  | zero =>
    by_cases hg : G 0=true
    · obtain ⟨d,hd,h⟩ := cover 0 (by decide) hg
      have : d=0 := by omega
      subst d
      exact root 0 G H (by simpa using h)
    · simp [count,List.range_succ,hg]
  | succ k ih =>
    by_cases hit : Dense H
    · exact root _ G H hit
    have left := ih (descend cover hit 0 (by decide))
    have right := ih (descend cover hit 1 (by decide))
    rw [show k+1+7=k+7+1 by omega,Nat.pow_succ,Nat.pow_succ 2 (k+7),
      Nat.mul_comm (2^k),Nat.mul_comm (2^(k+7)),splitCount,splitCount,Nat.mul_add]
    exact Nat.add_le_add left right

theorem progression (G H : Nat → Bool) (a D k : Nat)
    (cover : ∀ i, i<2^k → G (a+D*i)=true → ∃ d, d≤k ∧
      Dense (fun v => H (a+D*(i%2^d+2^d*v)))) :
    7*count (2^k) (fun i => G (a+D*i)) ≤ count (2^(k+7)) (fun i => H (a+D*i)) :=
  adaptive (G:=fun i => G (a+D*i)) (H:=fun i => H (a+D*i)) cover

theorem pack (a : Nat) (xs ys : List Nat) (nd : xs.Nodup)
    (into : ∀ v ∈ xs, a≤v ∧ v-a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨lx,hx⟩ := into x (by simp)
    have sub : ∀ v ∈ xs, a≤v ∧ v-a ∈ ys.erase (x-a) := by
      intro v hv
      obtain ⟨lv,hit⟩ := into v (by simp [hv])
      have ne : v-a≠x-a := by
        intro eq
        have same : v=x := by omega
        exact nd.1 (same ▸ hv)
      exact ⟨lv,(List.mem_erase_of_ne ne).2 hit⟩
    have le := ih _ nd.2 sub
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at le
    rw [List.length_cons]
    omega

theorem ofSeven {P : Nat → Bool}
    (seven : ∀ a : Nat, ∃ us : List Nat, us.length=7 ∧ us.Nodup ∧
      ∀ u ∈ us, a≤u ∧ u<a+128 ∧ P u=true) : Dense P := by
  intro b
  obtain ⟨us,len,nd,ok⟩ := seven (128*b)
  rw [← len]
  apply pack (128*b) us _ nd
  intro u hu
  obtain ⟨lo,hi,h⟩ := ok u hu
  refine ⟨lo,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩⟩
  change P (128*b+(u-128*b))=true
  rwa [Nat.add_sub_of_le lo]

end Mer424
