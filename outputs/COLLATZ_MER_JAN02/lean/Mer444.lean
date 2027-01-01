import TerrasClock

namespace Mer444
open TerrasClock

def weight (p0 p1 : Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => weight p0 p1 z n *
      (if orbit z n % 2 = 0 then p0 else p1) (orbit z (n+1))

def mass (p0 p1 : Nat → Nat) (n : Nat) (xs : List Nat) :=
  (xs.map (fun z => weight p0 p1 z n)).sum

def evenAt (n z : Nat) := decide (orbit z n % 2 = 0)

theorem splitMass (p0 p1 : Nat → Nat) (n y : Nat) (xs : List Nat)
    (hits : ∀ z ∈ xs, orbit z (n+1) = y) :
    mass p0 p1 (n+1) xs =
      mass p0 p1 n (xs.filter (evenAt n)) * p0 y +
      mass p0 p1 n (xs.filter (fun z => !(evenAt n z))) * p1 y := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih =>
    have hz := hits z (by simp)
    have tail := ih (fun w hw => hits w (by simp [hw]))
    unfold mass at tail ⊢
    by_cases h : orbit z n % 2 = 0
    · simp [List.filter_cons,evenAt,h,weight,hz,Nat.add_mul] at tail ⊢
      omega
    · simp [List.filter_cons,evenAt,h,weight,hz,Nat.add_mul] at tail ⊢
      omega

theorem kraft {B : Nat} {p0 p1 : Nat → Nat} (budget : ∀ y, p0 y+p1 y ≤ B)
    (n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y) :
    mass p0 p1 n xs ≤ B^n := by
  induction n generalizing y xs with
  | zero =>
    match xs with
    | [] => simp [mass]
    | [z] => simp [mass,weight]
    | z::w::zs =>
      have hz : z=y := hits z (by simp)
      have hw : w=y := hits w (by simp)
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [hz,hw]))
  | succ n ih =>
    have left := ih (2*y) (xs.filter (evenAt n)) (nd.filter _) (by
      intro z hz
      obtain ⟨mem,h⟩ := List.mem_filter.mp hz
      simp only [evenAt,decide_eq_true_eq] at h
      rw [← hits z mem,orbit_succ,shortcut_even h])
    have right := ih ((2*y-1)/3) (xs.filter (fun z => !(evenAt n z))) (nd.filter _) (by
      intro z hz
      obtain ⟨mem,h⟩ := List.mem_filter.mp hz
      simp [evenAt] at h
      have eq := shortcut_odd (x:=orbit z n) (by omega)
      rw [← hits z mem,orbit_succ]
      omega)
    rw [splitMass p0 p1 n y xs hits,Nat.pow_succ]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ left)
      (Nat.mul_le_mul_right _ right)) (by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (budget y))

theorem lower {p0 p1 : Nat → Nat} {n W : Nat} (xs : List Nat)
    (floor : ∀ z ∈ xs, W ≤ weight p0 p1 z n) :
    W*xs.length ≤ mass p0 p1 n xs := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (floor z (by simp)) (ih (fun w hw => floor w (by simp [hw])))

theorem multiplicity {B W : Nat} {p0 p1 : Nat → Nat} (budget : ∀ y, p0 y+p1 y ≤ B)
    (n y : Nat) (xs : List Nat) (nd : xs.Nodup)
    (hits : ∀ z ∈ xs, orbit z n = y)
    (floor : ∀ z ∈ xs, W ≤ weight p0 p1 z n) :
    W*xs.length ≤ B^n :=
  Nat.le_trans (lower xs floor) (kraft budget n y xs nd hits)

end Mer444
