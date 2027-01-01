import Std

/-! Finite difference identities on the integer interval [0,M].
    G and H are the numerators at scale M. This module treats only
    the boundary equations and their uniqueness, with no stochastic assumptions. -/
namespace R370GreenExit

def G (M i a : Nat) : Nat := 2 * min a i * (M - max a i)
def H (a : Nat) : Nat := a

theorem green_boundary (M i : Nat) : G M i 0 = 0 ∧ G M i M = 0 := by
  unfold G
  have e : M - max M i = 0 := by omega
  simp [e]

theorem green_bound (M i a : Nat) : G M i a ≤ 2*M*min a i := by
  calc
    G M i a ≤ 2 * min a i * M := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2*M*min a i := by ac_rfl

private theorem left_side (M i a : Nat) (h : a ≤ i) :
    G M i a = 2*a*(M-i) := by
  rw [G, Nat.min_eq_left h, Nat.max_eq_right h]

private theorem right_side (M i a : Nat) (h : i ≤ a) :
    G M i a = 2*i*(M-a) := by
  rw [G, Nat.min_eq_right h, Nat.max_eq_left h]

theorem rise (M i a : Nat) (h : a < i) :
    G M i (a+1) = G M i a + 2*(M-i) := by
  rw [left_side M i (a+1) h, left_side M i a (Nat.le_of_lt h), Nat.mul_succ, Nat.add_mul]

theorem fall (M i a : Nat) (h : i ≤ a) (ha : a < M) :
    G M i a = G M i (a+1) + 2*i := by
  rw [right_side M i a h, right_side M i (a+1) (by omega),
      show M-a=M-(a+1)+1 by omega, Nat.mul_succ]

theorem green_recurrence (M i a : Nat) (hi : 0<i) (hiM : i<M) (ha : 0<a) (haM : a<M) :
    2*G M i a = G M i (a-1) + G M i (a+1) + 2*M*(if a=i then 1 else 0) := by
  by_cases eq : a=i
  · subst a
    have l := rise M i (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at l
    have r := fall M i i (Nat.le_refl _) hiM
    rw [if_pos rfl, Nat.mul_one]
    omega
  · rw [if_neg eq, Nat.mul_zero]
    by_cases h : a<i
    · have l := rise M i (a-1) (by omega)
      rw [Nat.sub_add_cancel ha] at l
      have r := rise M i a h
      omega
    · have l := fall M i (a-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel ha] at l
      have r := fall M i a (by omega) haM
      omega

theorem exit_boundary (M : Nat) : H 0 = 0 ∧ H M = M := ⟨rfl,rfl⟩

theorem exit_harmonic (M a : Nat) (ha : 0<a) (_haM : a<M) :
    2*H a = H (a-1)+H (a+1) := by
  unfold H
  omega

-- Signed differences avoid truncated subtraction even for decreasing solutions.
private theorem zero_boundary (M : Nat) (u : Nat → Int) (h0 : u 0=0) (hM : u M=0)
    (hu : ∀ a, 0<a → a<M → 2*u a = u (a-1)+u (a+1)) :
    ∀ a, a≤M → u a=0 := by
  have slope (k : Nat) (hk : k<M) : u (k+1)-u k = u 1 := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have next := hu (k+1) (by omega) hk
      rw [Nat.add_sub_cancel] at next
      have prev := ih (by omega)
      omega
  have linear (k : Nat) (hk : k≤M) : u k = (k:Int)*u 1 := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have step := slope k hk
      have prev := ih (by omega)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  intro a ha
  by_cases empty : M=0
  · rw [show a=0 by omega, h0]
  · have endpt : (M:Int)*u 1 = 0 := (linear M (Nat.le_refl _)).symm.trans hM
    have flat : u 1=0 := (Int.mul_eq_zero.mp endpt).resolve_left (by omega)
    rw [linear a ha, flat, Int.mul_zero]

-- Two solutions with a common forcing term and common boundary data
-- agree everywhere on the interval. No values outside [0,M] are constrained.
theorem unique_int (M : Nat) (f g p : Nat → Int) (h0 : f 0=g 0) (hM : f M=g M)
    (hf : ∀ a, 0<a → a<M → 2*f a = f (a-1)+f (a+1)+p a)
    (hg : ∀ a, 0<a → a<M → 2*g a = g (a-1)+g (a+1)+p a) :
    ∀ a, a≤M → f a=g a := by
  have flat := zero_boundary M (fun j => f j - g j) (by dsimp only; omega) (by dsimp only; omega) (by
    intro a ha haM
    dsimp only
    have ef := hf a ha haM
    have eg := hg a ha haM
    omega)
  intro a ha
  have h : f a - g a = 0 := flat a ha
  omega

theorem unique_nat (M : Nat) (f g p : Nat → Nat) (h0 : f 0=g 0) (hM : f M=g M)
    (hf : ∀ a, 0<a → a<M → 2*f a = f (a-1)+f (a+1)+p a)
    (hg : ∀ a, 0<a → a<M → 2*g a = g (a-1)+g (a+1)+p a) :
    ∀ a, a≤M → f a=g a := by
  have eq := unique_int M (fun j => f j) (fun j => g j) (fun j => p j)
    (by dsimp only; omega) (by dsimp only; omega)
    (by intro a ha haM; dsimp only; have e := hf a ha haM; omega)
    (by intro a ha haM; dsimp only; have e := hg a ha haM; omega)
  intro a ha
  have e : (f a : Int) = (g a : Int) := eq a ha
  omega

theorem green_unique (M i : Nat) (hi : 0<i) (hiM : i<M)
    (f : Nat → Nat) (h0 : f 0=0) (hM : f M=0)
    (hf : ∀ a, 0<a → a<M → 2*f a = f (a-1)+f (a+1)+2*M*(if a=i then 1 else 0)) :
    ∀ a, a≤M → f a=G M i a :=
  unique_nat M f (G M i) (fun a => 2*M*(if a=i then 1 else 0))
    (h0.trans (green_boundary M i).1.symm) (hM.trans (green_boundary M i).2.symm)
    hf (fun a => green_recurrence M i a hi hiM)

theorem exit_unique (M : Nat) (f : Nat → Nat) (h0 : f 0=0) (hM : f M=M)
    (hf : ∀ a, 0<a → a<M → 2*f a = f (a-1)+f (a+1)) :
    ∀ a, a≤M → f a=H a :=
  unique_nat M f H (fun _ => 0) h0 hM hf (exit_harmonic M)

end R370GreenExit
