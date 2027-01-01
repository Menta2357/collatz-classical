import Std

/-! Finite parity prefixes for the shortcut map. Steps are numbered from zero. -/
namespace R370ParityPrefix

def T (x : Nat) : Nat := if x % 2 = 1 then (3*x+1)/2 else x/2

def iter (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => T (iter x n)

def Agree (x y n : Nat) : Prop :=
  ∀ j : Nat, j < n → iter x j % 2 = iter y j % 2

theorem shift (x j : Nat) : iter x (j+1) = iter (T x) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter, ih]; rfl

theorem agree_succ (x y n : Nat) :
    Agree x y (n+1) ↔ x%2 = y%2 ∧ Agree (T x) (T y) n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), ?_⟩
    intro j hj
    rw [← shift, ← shift]
    exact h (j+1) (by omega)
  · rintro ⟨p,h⟩ (_|j) hj
    · exact p
    · rw [shift, shift]
      exact h j (by omega)

-- Work with signed differences throughout. No ordering of the arms is needed.
theorem cancel_three (n : Nat) (z : Int) :
    (2:Int)^n ∣ 3*z ↔ (2:Int)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ']
    constructor
    · intro h
      have e : (2:Int) ∣ 3*z := Int.dvd_trans (Int.dvd_mul_right _ _) h
      obtain ⟨t,rfl⟩ : (2:Int) ∣ z := by omega
      rw [Int.mul_left_comm, Int.mul_dvd_mul_iff_left (by decide : (2:Int)≠0)] at h
      exact Int.mul_dvd_mul (Int.dvd_refl _) ((ih t).mp h)
    · intro h
      exact Int.dvd_trans h (Int.dvd_mul_left _ _)

theorem congr_iff (x y n : Nat) :
    x % 2^n = y % 2^n ↔ (2:Int)^n ∣ (x:Int) - y := by
  rw [← Int.ofNat_inj, Int.natCast_emod, Int.natCast_emod, Int.natCast_pow,
      Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  rfl

theorem same_bit (x y n : Nat) (p : x%2 = y%2) :
    (2:Int)^n ∣ (T x:Int) - T y ↔ (2:Int)^(n+1) ∣ (x:Int) - y := by
  rw [Int.pow_succ', ← Int.mul_dvd_mul_iff_left (by decide : (2:Int)≠0)
      (b := (2:Int)^n) (c := (T x:Int) - T y)]
  by_cases odd : x%2 = 1
  · have eq : 2*((T x:Int)-T y) = 3*((x:Int)-y) := by
      unfold T; rw [if_pos odd, if_pos (p.symm.trans odd)]; omega
    rw [eq, ← Int.pow_succ', cancel_three]
  · have eq : 2*((T x:Int)-T y) = (x:Int)-y := by
      unfold T; rw [if_neg odd, if_neg (by omega : y%2≠1)]; omega
    rw [eq]

theorem parity_iff (x y n : Nat) : Agree x y n ↔ x % 2^n = y % 2^n := by
  induction n generalizing x y with
  | zero => simp [Agree, Nat.mod_one]
  | succ n ih =>
    rw [agree_succ, ih, congr_iff, congr_iff]
    constructor
    · rintro ⟨p,h⟩
      exact (same_bit x y n p).mp h
    · intro h
      have e : (2:Int) ∣ (x:Int) - y := by
        rw [Int.pow_succ'] at h
        exact Int.dvd_trans (Int.dvd_mul_right _ _) h
      have p : x%2 = y%2 := by omega
      exact ⟨p, (same_bit x y n p).mpr h⟩

theorem affine_iff (x y i n : Nat) (B : Int) (rel : (y:Int) = 3^i*x + B) :
    Agree x y n ↔ (2:Int)^n ∣ (3^i - 1)*(x:Int) + B := by
  rw [parity_iff, eq_comm, congr_iff, rel, Int.sub_mul, Int.one_mul]
  rw [show (3:Int)^i*x + B - x = 3^i*x - x + B by omega]

end R370ParityPrefix
