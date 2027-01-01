import Lean

namespace CollatzFusions.F2

def seed (t : Nat) : Nat := 45305271685306761608475 + 2^76 * t

/-- The Cogentic T50 cylinder misses the denominator-139 Weaver–Leen input gate. -/
theorem seed_gate_mod64 (t : Nat) :
    (139 * seed t + 3767) % 64 = 32 := by
  unfold seed
  have hpow : 2^76 % 64 = 0 := by decide
  simp [Nat.mul_add, Nat.add_mod, Nat.mul_mod, hpow]

theorem no_weaver_leen_input (t r u : Nat) (hr : 1 ≤ r) :
    139 * seed t + 3767 ≠ 2^(11*r+1) * u := by
  intro heq
  have hmod := seed_gate_mod64 t
  rw [heq] at hmod
  have hexp : 6 ≤ 11*r+1 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hexp
  have hdiv : 2^(6+k) * u % 64 = 0 := by
    simp [Nat.pow_add, Nat.mul_assoc]
  rw [hk, hdiv] at hmod
  omega

end CollatzFusions.F2
