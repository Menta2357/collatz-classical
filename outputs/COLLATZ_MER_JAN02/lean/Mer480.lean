import Mer479
namespace Mer480
open TerrasClock Mer422 Mer478 Mer479

def orig (h : Nat) := List.range' (2^h) (2^h)
def f (h t w : Nat) := (sources h t w).length
def cost (h t w : Nat) := (w+1)*(f h t w)^2
def Gplus (h t : Nat) (F : List Nat) := (F.map (cost h t)).sum
def hit (t : Nat) (F : List Nat) (x : Nat) := decide (orbit x t ∈ F)
def countHit (h t : Nat) (F : List Nat) := ((orig h).filter (hit t F)).length

theorem separate (t w : Nat) (F X : List Nat) (g : Nat → Nat) (no : w ∉ F) :
    (((X.filter (hit t (w::F))).map g).sum) =
      ((X.filter (fun x => decide (orbit x t=w))).map g).sum +
      ((X.filter (hit t F)).map g).sum := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    by_cases h : orbit x t=w
    · simp [List.filter_cons,hit,h,no] at ih ⊢
      omega
    · have eq : hit t (w::F) x=hit t F x := by simp [hit,h]
      cases e : hit t F x <;>
        simp only [List.filter_cons,eq,e,decide_eq_true_eq,h,ite_false,ite_true,
          Bool.false_eq_true,List.map_cons,List.sum_cons] <;> omega

theorem partition (h t : Nat) (F : List Nat) (g : Nat → Nat) (nd : F.Nodup) :
    (F.map (fun w => ((sources h t w).map g).sum)).sum =
      (((orig h).filter (hit t F)).map g).sum := by
  induction F with
  | nil =>
    have e : hit t [] = fun _ => false := by funext x; simp [hit]
    have empty (xs : List Nat) : xs.filter (fun _ => false) = [] := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.filter_cons,ih]
    simp [e,empty]
  | cons w F ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih tail,separate t w F _ g no]
    rfl

theorem hits (h t : Nat) (F : List Nat) (nd : F.Nodup) :
    countHit h t F = (F.map (f h t)).sum := by
  have one (xs : List Nat) : (xs.map (fun _ => 1 : Nat → Nat)).sum=xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,Nat.add_comm]
  simpa only [one,countHit,f] using (partition h t F (fun _ => 1) nd).symm

theorem subtotal (g : Nat → Nat) (X : List Nat) (P : Nat → Bool) :
    ((X.filter P).map g).sum ≤ (X.map g).sum := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons x X ih => cases e : P x <;> simp [List.filter_cons,e] <;> omega

theorem shift (a n : Nat) (g : Nat → Nat) :
    ((List.range' a n).map g).sum = total n (fun i => g (a+i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_1_concat,List.map_append,Mer477.appendSum,ih,Mer422.succ]
    simp

theorem budget (h t : Nat) (le : t≤h) :
    2*M h t*((orig h).map (charge t)).sum = (t+2)*4^h := by
  obtain ⟨hp,ha⟩ := Mer478.octave h t le
  have eq : 2*((orig h).map (charge t)).sum=(t+2)*2^(h+t) := by
    unfold orig
    rw [shift]
    have e := lin (2^h) 1 2 (fun i => p (2^h+i) t) (fun i => A (2^h+i) t)
    simp only [Nat.one_mul,hp] at e
    unfold charge
    rw [e,Nat.add_mul]
    omega
  rw [Nat.mul_comm 2,Nat.mul_assoc,eq,Nat.mul_left_comm]
  have e : M h t*2^(h+t)=4^h := by
    unfold M
    rw [← Nat.pow_add,show h-t+(h+t)=2*h by omega,Nat.pow_mul]
  rw [e]

theorem globalBound (h t : Nat) (le : t≤h) (F : List Nat) (nd : F.Nodup) :
    Gplus h t F ≤ (t+2)*4^h := by
  have pay (L : List Nat) : Gplus h t L ≤
      2*M h t*(L.map (fun w => ((sources h t w).map (charge t)).sum)).sum := by
    induction L with
    | nil => simp [Gplus]
    | cons w L ih =>
      unfold Gplus at *
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (localFiber h t w le) ih
  apply Nat.le_trans (pay F)
  rw [partition h t F _ nd,← budget h t le]
  exact Nat.mul_le_mul_left _ (subtotal _ _ _)

theorem cauchy (h t R : Nat) (le : t≤h) (F : List Nat) (nd : F.Nodup)
    (lo : ∀ w ∈ F, R≤w) :
    (R+1)*(countHit h t F)^2 ≤ F.length*(t+2)*4^h := by
  have lower (L : List Nat) (ok : ∀ w ∈ L, R≤w) :
      (R+1)*((L.map (f h t)).map (fun x => x^2)).sum ≤ Gplus h t L := by
    induction L with
    | nil => simp [Gplus]
    | cons w L ih =>
      unfold Gplus
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (ok w (by simp))))
        (ih (fun y hy => ok y (by simp [hy])))
  rw [hits h t F nd]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Mer477.cauchy _))
  rw [List.length_map,Nat.mul_left_comm,Nat.mul_assoc F.length]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (lower F lo) (globalBound h t le F nd))

end Mer480
