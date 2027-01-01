import Mer455

namespace Mer456
open Mer455

def arm (F0 F1 : Nat) (b : Bool) := if b then F1 else F0

def Center (D X a m : Nat) : Prop :=
  ∃ H L : Nat, X = H*B^(D+1) + a*B^D + L ∧ (B-1)*L ≤ m*C*B^D

theorem shift {D r X a : Nat} (hr : r≤D) (atDigit : At X (D-r) a) :
    Center D (B^r*X) a 1 := by
  obtain ⟨p,s,eq,cap⟩ := atDigit
  refine ⟨p,B^r*s,?_,?_⟩
  · rw [eq,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (B^r) p,
        Nat.mul_left_comm (B^r) a,← Nat.pow_add,← Nat.pow_add,
        show r+(D-r+1)=D+1 by omega, Nat.add_sub_of_le hr]
  · unfold Cap at cap
    have low := Nat.le_trans (Nat.le_add_right _ C) cap
    have h := Nat.mul_le_mul_left (B^r) low
    rw [Nat.mul_left_comm (B^r) (B-1),Nat.mul_left_comm (B^r) C,
        ← Nat.pow_add,Nat.add_sub_of_le hr] at h
    rw [Nat.one_mul]
    exact h

def Aligned (D F0 F1 : Nat) (l : Mer452.Labels) :=
  ∀ r≤D, ∀ b : Bool, Center D (B^r*arm F0 F1 b) (Mer452.table l r b) 1

theorem labels {D F0 F1 : Nat} (good : Good (D+1) F0 F1) :
    ∃ l : Mer452.Labels, Aligned D F0 F1 l := by
  have pair (r : Nat) (hr : r≤D) :=
    good.2.2 r (D-r) (by omega)
  let l : Mer452.Labels := fun r =>
    if hr : r≤D then Classical.choose (pair r hr) else (0,false)
  refine ⟨l,?_⟩
  intro r hr b
  have h := Classical.choose_spec (pair r hr)
  unfold Mer452.table l
  rw [dif_pos hr]
  cases b
  · exact shift hr h.1
  · exact shift hr h.2

theorem combine {D X Y a b m n : Nat} (x : Center D X a m) (y : Center D Y b n) :
    Center D (X+Y) (a+b) (m+n) := by
  obtain ⟨p,s,ex,hx⟩ := x
  obtain ⟨q,t,ey,hy⟩ := y
  refine ⟨p+q,s+t,?_,?_⟩
  · rw [ex,ey,Nat.add_mul,Nat.add_mul]
    ac_rfl
  · rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add hx hy

abbrev Item := Nat × Bool

def packedSum (F0 F1 : Nat) (xs : List Item) :=
  (xs.map (fun x => B^x.1*arm F0 F1 x.2)).sum

def priceSum (l : Mer452.Labels) (xs : List Item) :=
  (xs.map (fun x => Mer452.table l x.1 x.2)).sum

theorem linear {D F0 F1 : Nat} {l : Mer452.Labels} (hl : Aligned D F0 F1 l)
    (xs : List Item) (valid : ∀ x ∈ xs, x.1≤D) :
    Center D (packedSum F0 F1 xs) (priceSum l xs) xs.length := by
  induction xs with
  | nil => exact ⟨0,0,by simp [packedSum,priceSum],by simp⟩
  | cons x xs ih =>
    have h := combine (hl x.1 (valid x (by simp)) x.2)
      (ih (fun u hu => valid u (by simp [hu])))
    rw [Nat.add_comm 1] at h
    exact h

theorem extract {D X a m : Nat} (hx : Center D X a m) (small : m*C<B-1)
    (fit : a<B) : X/B^D%B=a := by
  obtain ⟨H,L,eq,h⟩ := hx
  have p : 0<B^D := Nat.pow_pos (by decide)
  have low : L<B^D := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right small p))
  rw [eq,Nat.pow_succ,Nat.mul_comm (B^D) B,← Nat.mul_assoc H,← Nat.add_mul,
      Nat.add_comm _ L,Nat.mul_comm (H*B+a),Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt low,Nat.zero_add,Nat.add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt fit]

theorem priceBound (l : Mer452.Labels) (xs : List Item) :
    priceSum l xs ≤ xs.length*C := by
  induction xs with
  | nil => simp [priceSum]
  | cons x xs ih =>
    have h : Mer452.table l x.1 x.2 ≤ C :=
      Nat.le_trans (Mer452.dictionary (l x.1).1 (xor x.2 (l x.1).2)).2.1 (by decide)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add h ih

theorem digit {D F0 F1 : Nat} {l : Mer452.Labels} (hl : Aligned D F0 F1 l)
    (xs : List Item) (valid : ∀ x ∈ xs, x.1≤D) (size : xs.length≤2^48) :
    packedSum F0 F1 xs / B^D % B = priceSum l xs := by
  have small : xs.length*C<B-1 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right C size) (by decide)
  exact extract (linear hl xs valid) small
    (Nat.lt_of_le_of_lt (priceBound l xs) (Nat.lt_trans small (by decide)))

end Mer456
