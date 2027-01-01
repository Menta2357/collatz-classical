import Mer478
namespace Mer479
open TerrasClock Mer478

def M (h t : Nat) := 2^(h-t)
def Here (h t w x : Nat) := 2^h≤x ∧ x<2^(h+1) ∧ orbit x t=w
def charge (t x : Nat) := p x t + 2*A x t
def sources (h t w : Nat) :=
  (List.range' (2^h) (2^h)).filter (fun x => decide (orbit x t=w))

theorem locate {h t w x : Nat} (le : t≤h) (hx : Here h t w x) :
    M h t*p x t ≤ w ∧ w < 2*M h t*p x t := by
  obtain ⟨lo,hi,rfl⟩ := hx
  have eq : M h t*2^t=2^h := by unfold M; rw [← Nat.pow_add,Nat.sub_add_cancel le]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<2^t from Nat.pow_pos (by decide))
    rw [exact_book,show 2^t*(M h t*p x t)=p x t*(M h t*2^t) by ac_rfl,eq]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo) (Nat.le_add_right ..)
  · apply Mer476.upper
    rw [Nat.mul_assoc,eq,Nat.mul_comm 2,← Nat.pow_succ]
    exact hi

theorem same {h t w x y : Nat} (le : t≤h) (hx : Here h t w x) (hy : Here h t w y) :
    p x t=p y t := by
  have aux {a b : Nat} (ha : Here h t w a) (hb : Here h t w b) :
      oddCount a t ≤ oddCount b t := by
    apply Nat.le_of_not_gt
    intro lt
    have grow : 2*p b t ≤ p a t := by
      apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<3) lt)
      rw [Nat.pow_succ,Nat.mul_comm]
      unfold p
      omega
    apply Nat.not_lt_of_ge _ (locate le hb).2
    rw [Nat.mul_assoc,Nat.mul_left_comm 2]
    exact Nat.le_trans (Nat.mul_le_mul_left _ grow) (locate le ha).1
  unfold p
  rw [Nat.le_antisymm (aux hx hy) (aux hy hx)]

theorem spread (xs : List Nat) (a c B : Nat) (start : c*a≤B)
    (ord : xs.Pairwise (· < ·)) (above : ∀ y ∈ xs, a<y)
    (cap : ∀ y ∈ xs, c*y≤B) : c*(a+xs.length)≤B := by
  induction xs generalizing a with
  | nil => exact start
  | cons y ys ih =>
    obtain ⟨gt,tail⟩ := List.pairwise_cons.mp ord
    have big := above y (by simp)
    apply Nat.le_trans _ (ih y (cap y (by simp)) tail gt (fun z hz => cap z (by simp [hz])))
    apply Nat.mul_le_mul_left
    rw [List.length_cons]
    omega

theorem distance {h t w x : Nat} (le : t≤h) (hx : Here h t w x)
    (xs : List Nat) (ord : xs.Pairwise (· < ·)) (above : ∀ y ∈ xs, x<y)
    (all : ∀ y ∈ xs, Here h t w y) : p x t*xs.length≤A x t := by
  have cap (y : Nat) (hy : Here h t w y) : p x t*y≤2^t*w := by
    rw [same le hx hy,← hy.2.2,exact_book]
    exact Nat.le_add_right ..
  have e := spread xs x _ _ (cap x hx) ord above (fun y hy => cap y (all y hy))
  rw [Nat.mul_add] at e
  unfold A
  rw [hx.2.2]
  omega

theorem increment {h t w x d : Nat} (le : t≤h) (hx : Here h t w x)
    (hd : p x t*d ≤ A x t) : (w+1)*(2*d+1) ≤ 2*M h t*charge t x := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (locate le hx).2)
  rw [Nat.mul_assoc (2*M h t)]
  apply Nat.mul_le_mul_left
  unfold charge
  rw [Nat.mul_add,Nat.mul_left_comm (p x t) 2,Nat.mul_one]
  omega

theorem insertion (h t w : Nat) (le : t≤h) (xs : List Nat)
    (ord : xs.Pairwise (· < ·)) (all : ∀ x ∈ xs, Here h t w x) :
    (w+1)*xs.length^2 ≤ 2*M h t*(xs.map (charge t)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨gt,tail⟩ := List.pairwise_cons.mp ord
    have hx := all x (by simp)
    have rest (y : Nat) (hy : y ∈ xs) := all y (by simp [hy])
    have add := increment le hx (distance le hx xs tail gt rest)
    rw [List.length_cons,List.map_cons,List.sum_cons,
      show (xs.length+1)^2=2*xs.length+1+xs.length^2 by
        simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega,
      Nat.mul_add (w+1),Nat.mul_add (2*M h t)]
    exact Nat.add_le_add add (ih tail rest)

theorem member (h t w x : Nat) : x ∈ sources h t w ↔ Here h t w x := by
  simp only [sources,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,Here,Nat.pow_succ]
  omega

theorem localFiber (h t w : Nat) (le : t≤h) :
    (w+1)*(sources h t w).length^2 ≤ 2*M h t*((sources h t w).map (charge t)).sum := by
  apply insertion h t w le
  · exact List.Pairwise.filter _ (List.pairwise_lt_range' 1)
  · exact fun x hx => (member h t w x).mp hx

end Mer479
