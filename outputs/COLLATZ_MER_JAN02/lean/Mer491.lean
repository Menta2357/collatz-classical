import Mer490
namespace Mer491
open Mer422 Mer481 Mer472 Mer490

variable (f : Nat → Nat → Bool)

def triple (i : Nat) := f i.log2 i || f i.log2 (3*i+2) || f i.log2 (27*i+20)

theorem covered (k h : Nat) (g : Nat → Nat)
    (inj : ∀ i j, g i=g j → i=j)
    (range : ∀ i<2^k, 2^h≤g i ∧ g i<2^(h+2)) :
    count (2^k) (fun i => f k (g i)) ≤
      (band (f k) h).length + (band (f k) (h+1)).length := by
  let L := (List.range (2^k)).filter (fun i => f k (g i))
  let S := band (f k) h ++ band (f k) (h+1)
  have nd : (L.map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (show L.Nodup from List.nodup_range.filter _).imp
      (fun {a b} ne eq => ne (inj a b eq))
  have sub (w : Nat) (hw : w ∈ L.map g) : w ∈ S := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hi
    have r := range i (List.mem_range.mp mem)
    rw [Nat.pow_succ 2 (h+1),Nat.pow_succ 2 h] at r
    simp only [S,List.mem_append,band,Mer480.orig,List.mem_filter,List.mem_range'_1,hit,
      Nat.pow_succ 2 h]
    by_cases b : g i < 2^h*2
    · exact Or.inl ⟨by omega,trivial⟩
    · exact Or.inr ⟨by omega,trivial⟩
  have one (xs : List Nat) : (xs.map (fun _ => 1 : Nat → Nat)).sum=xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  have e := Mer477.subset (fun _ => 1) _ S nd (fun w hw _ => sub w hw)
  rw [one,one,List.length_map] at e
  simpa only [S,List.length_append] using e

variable (A B : Nat → Nat)
def Bound (k : Nat) := ∀ h, k≤h → h≤k+5 →
  A k*(band (f k) h).length ≤ B k*2^h

theorem arm (k a : Nat) (hk : Bound f A B k) (ha : a≤4) (g : Nat → Nat)
    (inj : ∀ i j, g i=g j → i=j)
    (range : ∀ i<2^k, 2^(k+a)≤g i ∧ g i<2^(k+a+2)) :
    A k*count (2^k) (fun i => f k (g i)) ≤
      B k*2^k*(2^a+2^(a+1)) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (covered f k (k+a) g inj range))
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add
    (hk (k+a) (by omega) (by omega))
    (hk (k+a+1) (by omega) (by omega)))
  rw [Nat.add_assoc k a 1,Nat.pow_add 2 k a,Nat.pow_add 2 k (a+1),
    ← Nat.mul_assoc (B k),← Nat.mul_assoc (B k),← Nat.mul_add]
  exact Nat.le_refl _

theorem union (k : Nat) (hk : Bound f A B k) :
    A k*Mer472.layer (triple f) k ≤ 55*B k*2^k := by
  let d := fun j => f k (2^k+j)
  let x := fun j => f k (3*(2^k+j)+2)
  let y := fun j => f k (27*(2^k+j)+20)
  have px := arm f A B k 1 hk (by decide) (fun j => 3*(2^k+j)+2)
    (by intro i j e; dsimp only at e; omega) (by intro i hi; dsimp only; rw [Nat.pow_add 2 (k+1),Nat.pow_succ 2 k]; omega)
  have py := arm f A B k 4 hk (by decide) (fun j => 27*(2^k+j)+20)
    (by intro i j e; dsimp only at e; omega) (by intro i hi; dsimp only; rw [Nat.pow_add 2 (k+4),Nat.pow_add 2 k 4]; omega)
  have pd := (hk (k) (by omega) (by omega))
  rw [Mer482.length] at pd
  let dx := fun j => d j || x j
  have join : Mer472.layer (triple f) k ≤ count (2^k) d + count (2^k) x + count (2^k) y := by
    apply Nat.le_trans _ (Nat.add_le_add_right
      (Mer462.union (2^k) dx d x (by intro j e; exact Bool.or_eq_true_iff.mp e)) _)
    apply Nat.le_trans _ (Mer462.union (2^k) (fun j => dx j || y j) dx y
      (by intro j e; exact Bool.or_eq_true_iff.mp e))
    apply Mer466.mono
    intro j hj
    unfold triple
    rw [Mer472.level k j hj]
    exact id
  apply Nat.le_trans (Nat.mul_le_mul_left _ join)
  rw [Nat.mul_add,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add pd px) py)
  rw [Nat.mul_assoc 55]
  omega

def P := triple Mer490.failAt

theorem scaled (k : Nat) (hk : 2000≤k) :
    2^(16*b k)*layer P k ≤ 165*(k+7)^2*2^k := by
  have g := union Mer490.failAt (fun j => 2^(16*b j)) (fun j => 3*(j+7)^2) k
    (fun _ lo hi => Mer490.physical hk lo hi)
  simpa only [P, ← Nat.mul_assoc] using g

theorem growth (d : Nat) :
    24484262622+4080710436*d ≤ 24484262622*2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

theorem absorb (k : Nat) (big : 5≤b k) :
    165*(k+7)^2*2^b k ≤ 16*2^(16*b k) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le big
  have cap : (k+7) ≤ 24484262622*2^d := by
    apply Nat.le_trans _ (growth d)
    unfold b at hd
    omega
  calc
    _ ≤ 165*(24484262622*2^d)^2*2^b k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))
    _ = 165*24484262622^2*2^(d*2)*2^b k := by
      rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc 165]
    _ ≤ 2^77*2^(d*2)*2^b k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := by
      rw [← Nat.pow_add,← Nat.pow_add,show 16=2^4 by decide,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem octave (k : Nat) : layer P k * 2^b k ≤ 16*2^k := by
  by_cases big : 5≤b k
  · have hk : 2000≤k := by unfold b at big; omega
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^(16*b k) from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (scaled k hk))
    rw [Nat.mul_right_comm (165*(k+7)^2),← Nat.mul_assoc (2^(16*b k)),Nat.mul_comm _ 16]
    exact Nat.mul_le_mul_right _ (absorb k big)
  · have card : layer P k ≤ 2^k := by
      simpa [layer,Mer422.count] using List.length_filter_le (fun j => P (2^k+j)) (List.range (2^k))
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : b k≤4)) card

end Mer491
