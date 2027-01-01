/- Copyright(c)2026 M.Sharpe. Ported under the MIT License;
full copyright and permission notice retained in SHARPE_LICENSE. -/
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Source port from msharpe248/collatz, historical commit
ec8174b567d5cab4960024782210b5f5db02bd3a (Lean4.27.0-rc1),
replayed in this project under Lean4.21.0. Exact source fragments and
proof adaptations are pinned in SHARPE_PORT_CONTRACT.json.
No universal transfer or convergence premise is discharged here. -/
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2048
namespace Collatz

-- Pinned primary: NoGo.lean :: terras
def terras (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

-- Pinned primary: NoGo.lean :: terras_iter
def terras_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => terras_iter t (terras n)

-- Pinned primary: NoGo.lean :: terras_iter_add
theorem terras_iter_add (s t n : ℕ) :
    terras_iter t (terras_iter s n) = terras_iter (s + t) n := by
  induction s generalizing n with
  | zero => simp [terras_iter]
  | succ s ih =>
    have h : s + 1 + t = (s + t) + 1 := by omega
    rw [h]
    simp only [terras_iter]
    exact ih (terras n)

-- Pinned primary: NoGo.lean :: terras_iter_succ'
theorem terras_iter_succ' (t n : ℕ) :
    terras_iter (t + 1) n = terras (terras_iter t n) := by
  rw [← terras_iter_add t 1 n]
  rfl

-- Pinned primary: Density.lean :: two_mul_terras_odd
theorem two_mul_terras_odd (n : ℕ) (h : n % 2 = 1) :
    2 * terras n = 3 * n + 1 := by
  unfold terras
  rw [if_neg (by omega : ¬ n % 2 = 0)]
  omega

-- Pinned primary: Density.lean :: two_mul_terras_even
theorem two_mul_terras_even (n : ℕ) (h : n % 2 = 0) :
    2 * terras n = n := by
  unfold terras
  rw [if_pos h]
  omega

-- Pinned primary: Density.lean :: terras_pos
theorem terras_pos (n : ℕ) (hn : 0 < n) : 0 < terras n := by
  unfold terras
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h]; omega
  · rw [if_neg (by omega : ¬ n % 2 = 0)]; omega

-- Pinned primary: Density.lean :: terras_iter_pos
theorem terras_iter_pos (t : ℕ) : ∀ n, 0 < n → 0 < terras_iter t n := by
  induction t with
  | zero => intro n hn; exact hn
  | succ t ih => intro n hn; exact ih (terras n) (terras_pos n hn)

-- Pinned primary: AffineConvergence.lean :: ReachesOne
def ReachesOne (n : ℕ) : Prop := ∃ t, terras_iter t n = 1

-- Pinned primary: AffineConvergence.lean :: ReachesOne.step_iff
theorem ReachesOne.step_iff (n : ℕ) : ReachesOne (terras n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t+1, ht⟩
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      change n = 1 at ht
      rw [ht]
      exact ⟨1, rfl⟩
    | succ t => exact ⟨t, ht⟩

-- Pinned primary: AffineConvergence.lean :: ReachesOne.shift_iff
theorem ReachesOne.shift_iff (n k : ℕ) :
    ReachesOne (terras_iter k n) ↔ ReachesOne n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simpa only [terras_iter, ih] using step_iff n

-- Pinned primary: AffinePairReturn.lean :: AffineTransfer
def AffineTransfer (u : ℕ) : Prop := ReachesOne (3*u+2) → ReachesOne (27*u+20)

end Collatz
