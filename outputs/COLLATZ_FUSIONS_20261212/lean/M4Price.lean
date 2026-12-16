import Lean

namespace CollatzFusions.M4

def seed (h : Nat) : Nat :=
  2160925456010907817344283 + 9671406556917033397649408 * h

def terminal (h : Nat) : Nat :=
  8661769875333391833401881 + 38766491335360039793593446 * h

/-- Exact price guard at the first valuation-two continuation after Cogentic (4,1). -/
theorem price_guard (h : Nat) :
    243 * (seed h + 2) < 64 * (terminal h + 1) := by
  unfold seed terminal
  omega

theorem terminal_phase (h : Nat) : terminal h % 3 = 1 := by
  unfold terminal
  simp [Nat.add_mod, Nat.mul_mod]

end CollatzFusions.M4
