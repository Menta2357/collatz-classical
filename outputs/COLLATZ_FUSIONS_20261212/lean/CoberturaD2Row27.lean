import CoberturaInverted

namespace CollatzCharacterBridge.CoberturaD2Row27

open CoberturaInverted (X Y Converges Transfer cylinder converges_shift)
open TerrasClock (shortcut orbit oddCount additive)

def origin (h : Nat) : Nat := 27 + 20736 * h

def label (h : Nat) : Nat := 3 * (432 * h) + 1

/-- The four physical letters OOEO precede the logical letter P. -/
theorem physical_edges (h : Nat) :
    shortcut (origin h) = 41 + 31104 * h ∧
    shortcut (41 + 31104 * h) = 62 + 46656 * h ∧
    shortcut (62 + 46656 * h) = 31 + 23328 * h ∧
    shortcut (31 + 23328 * h) = Y (label h) := by
  have first := TerrasClock.shortcut_odd (show origin h % 2 = 1 by
    simp only [origin]
    omega)
  have second := TerrasClock.shortcut_odd (show (41 + 31104 * h) % 2 = 1 by omega)
  have third := TerrasClock.shortcut_even (show (62 + 46656 * h) % 2 = 0 by omega)
  have fourth := TerrasClock.shortcut_odd (show (31 + 23328 * h) % 2 = 1 by omega)
  simp only [origin] at first
  refine ⟨?_, by omega, by omega, ?_⟩
  · simp only [origin]
    omega
  · simp only [Y, label]
    omega

theorem physical_book (h : Nat) :
    orbit (origin h) 4 = Y (label h) ∧
    oddCount (origin h) 4 = 3 ∧ additive (origin h) 4 = 23 := by
  have shape : origin h = 27 + 2^4 * (1296 * h) := by
    simp only [origin, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul]
  obtain ⟨terminal, count, charge⟩ := cylinder 27 4 (1296*h)
  rw [shape]
  have base : orbit 27 4 = 47 := by decide
  have odds : oddCount 27 4 = 3 := by decide
  have cost : additive 27 4 = 23 := by decide
  rw [base, odds] at terminal
  refine ⟨terminal.trans ?_, count.trans odds, charge.trans cost⟩
  simp only [label, Y, Nat.mul_add, ←Nat.mul_assoc, Nat.reducePow, Nat.reduceMul, Nat.mul_one]
  omega

/-- P is used in the forward logical direction from X(s) to Y(s);
    the physical book then transports convergence back to the origin. -/
theorem transport (h : Nat) (assumeRestOne : ∀ k, Transfer (3*k+1))
    (atSource : Converges (X (label h))) : Converges (origin h) := by
  have atTarget : Converges (Y (label h)) := assumeRestOne (432*h) atSource
  rw [←(physical_book h).1] at atTarget
  exact (converges_shift (origin h) 4).mp atTarget

theorem contraposition (h : Nat) (assumeRestOne : ∀ k, Transfer (3*k+1))
    (failure : ¬Converges (origin h)) : ¬Converges (X (label h)) :=
  fun atSource => failure (transport h assumeRestOne atSource)

theorem endpoint_price (h : Nat) : 0 < X (label h) ∧ X (label h) < origin h := by
  simp only [X, label, origin]
  omega

/-- The induction premise is separate from the row and its transfer. -/
theorem exclude_minimal (h : Nat) (assumeRestOne : ∀ k, Transfer (3*k+1))
    (smaller : ∀ m, 0<m → m<origin h → Converges m) : Converges (origin h) := by
  obtain ⟨positive, price⟩ := endpoint_price h
  exact transport h assumeRestOne (smaller _ positive price)

end CollatzCharacterBridge.CoberturaD2Row27
