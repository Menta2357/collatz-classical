import Init.Omega

namespace R370Y58Height

def center (r : Nat) : Nat := 17236836690685678018 + 450283905890997363*r

def Good (h r : Nat) : Prop :=
  ∃ b : Nat, center r = 4^h*b ∧ (3^h*b)%64 = 2

/-- Lift an affine congruence one binary digit at a time. -/
theorem affinePowTwo (a b : Nat) (odd : b % 2 = 1) (k y : Nat) :
    ∃ r, r < 2^k ∧ (a+b*r) % 2^k = y % 2^k := by
  induction k with
  | zero => exact ⟨0, by decide, by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨r, hr, h⟩ := ih
    let m := 2^k
    have pos : 0 < m := Nat.pow_pos (by decide)
    change r < m at hr
    change (a+b*r)%m = y%m at h
    rw [Nat.pow_succ]
    by_cases same : ((a+b*r)/m)%2 = (y/m)%2
    · exact ⟨r, by omega, by rw [Nat.mod_mul, Nat.mod_mul, h, same]⟩
    · have shift : a+b*(r+m) = a+b*r+m*b := by
        rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm b m]
      have toggle : ((a+b*r)/m + b)%2 = (y/m)%2 := by omega
      refine ⟨r+m, by omega, ?_⟩
      rw [shift, Nat.mod_mul, Nat.mod_mul, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ pos, h, toggle]

private theorem pow129 (h : Nat) : (129^h)%64 = 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

private theorem inverseThree (h : Nat) : (3^h * (2 * 43^h))%64 = 2 := by
  rw [show 3^h * (2 * 43^h) = 2 * 129^h by
    rw [show (129:Nat) = 3*43 by decide, Nat.mul_pow]
    ac_rfl]
  rw [Nat.mul_mod, pow129 h]

private theorem scale (h : Nat) : 64 * 4^h = 2^(2*h+6) := by
  rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul, Nat.pow_add]
  rw [show (64:Nat) = 2^6 by decide, Nat.mul_comm]

private theorem goodOfResidue (h r : Nat)
    (same : center r % (4^h*64) = (4^h*(2*43^h)) % (4^h*64)) : Good h r := by
  have div := congrArg (fun z : Nat => z/4^h) same
  have rem := congrArg (fun z : Nat => z%4^h) same
  simp only [Nat.mod_mul_right_mod, Nat.mul_mod_right] at rem
  simp only [Nat.mod_mul_right_div_self] at div
  rw [Nat.mul_comm (4^h), Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < (4:Nat)))] at div
  refine ⟨center r/4^h, ?_, ?_⟩
  · have H := Nat.div_add_mod (center r) (4^h)
    rw [rem, Nat.add_zero] at H
    exact H.symm
  · rw [Nat.mul_mod, div, ← Nat.mul_mod]
    exact inverseThree h

theorem crt_iff (h r : Nat) :
    Good h r ↔ center r % (4^h*64) = (4^h*(2*43^h)) % (4^h*64) := by
  refine ⟨?_,goodOfResidue h r⟩
  rintro ⟨b,eq,phase⟩
  have inv : (2*43^h)%64 = b%64 := by
    calc
      (2*43^h)%64 = (43^h*((3^h*b)%64))%64 := by rw [phase,Nat.mul_comm 2]
      _ = (43^h*(3^h*b))%64 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (129^h*b)%64 := by
        rw [show (129:Nat) = 3*43 by decide, Nat.mul_pow]
        ac_rfl
      _ = b%64 := by
        rw [Nat.mul_mod, pow129 h]
        simp
  rw [eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, inv]

/-- For every height there is a complete progression of parameters with
the terminal residue 2. The representative is taken below its period. -/
theorem crt (h : Nat) : ∃ r0, r0 < 64*4^h ∧ ∀ t, Good h (r0+(64*4^h)*t) := by
  obtain ⟨r0, bound, H⟩ :=
    affinePowTwo 17236836690685678018 450283905890997363 (by decide)
      (2*h+6) (4^h*(2*43^h))
  rw [← scale] at bound H
  refine ⟨r0, bound, ?_⟩
  intro t
  apply goodOfResidue
  have he : center (r0+(64*4^h)*t) =
      center r0 + (4^h*64)*(450283905890997363*t) := by
    unfold center
    rw [Nat.mul_add,Nat.add_assoc]
    congr 1
    ac_rfl
  rw [he, Nat.add_mul_mod_self_left, Nat.mul_comm (4^h) 64]
  exact H

theorem heightOne : Good 1 146 := by
  exact ⟨20744571737692823254, by decide +kernel, by decide +kernel⟩

end R370Y58Height
