import Lean

namespace EscapeCapture

/- A physical accelerated Collatz step: the odd quotient makes the
   displayed exponent the exact 2-adic valuation of 3*x+1. -/
def PhysicalStep (a x y : Nat) : Prop :=
  x % 2 = 1 ∧ y % 2 = 1 ∧ 3 * x + 1 = 2 ^ a * y

def seed (n : Nat) : Nat := 2779 + 2916 * n
def source (n : Nat) : Nat := 1951 + 2048 * n
def common (n : Nat) : Nat := 4169 + 4374 * n

def s1 (n : Nat) : Nat := 2927 + 3072 * n
def s2 (n : Nat) : Nat := 4391 + 4608 * n
def s3 (n : Nat) : Nat := 6587 + 6912 * n
def s4 (n : Nat) : Nat := 9881 + 10368 * n
def s5 (n : Nat) : Nat := 7411 + 7776 * n
def s6 (n : Nat) : Nat := 11117 + 11664 * n

theorem source_path (n : Nat) :
    PhysicalStep 1 (source n) (s1 n) ∧
    PhysicalStep 1 (s1 n) (s2 n) ∧
    PhysicalStep 1 (s2 n) (s3 n) ∧
    PhysicalStep 1 (s3 n) (s4 n) ∧
    PhysicalStep 2 (s4 n) (s5 n) ∧
    PhysicalStep 1 (s5 n) (s6 n) ∧
    PhysicalStep 3 (s6 n) (common n) := by
  unfold PhysicalStep source s1 s2 s3 s4 s5 s6 common
  omega

theorem seed_path (n : Nat) : PhysicalStep 1 (seed n) (common n) := by
  unfold PhysicalStep seed common
  omega

theorem prices (n : Nat) :
    0 < source n ∧ source n < seed n ∧ seed n < common n := by
  unfold source seed common
  omega

theorem seed_book (n : Nat) : 2 * common n = 3 * seed n + 1 := by
  unfold common seed
  omega

theorem source_book (n : Nat) :
    2 ^ 10 * common n = 3 ^ 7 * source n + 2219 := by
  unfold common source
  omega

theorem capture (n : Nat) :
    PhysicalStep 1 (seed n) (common n) ∧
    PhysicalStep 1 (source n) (s1 n) ∧
    PhysicalStep 1 (s1 n) (s2 n) ∧
    PhysicalStep 1 (s2 n) (s3 n) ∧
    PhysicalStep 1 (s3 n) (s4 n) ∧
    PhysicalStep 2 (s4 n) (s5 n) ∧
    PhysicalStep 1 (s5 n) (s6 n) ∧
    PhysicalStep 3 (s6 n) (common n) ∧
    0 < source n ∧ source n < seed n ∧ seed n < common n ∧
    2 * common n = 3 * seed n + 1 ∧
    2 ^ 10 * common n = 3 ^ 7 * source n + 2219 := by
  rcases source_path n with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases prices n with ⟨hp, hl, hh⟩
  exact ⟨seed_path n, h1, h2, h3, h4, h5, h6, h7,
    hp, hl, hh, seed_book n, source_book n⟩

/- The induction transfer is deliberately conditional: P is any property
   preserved in both directions along a physical accelerated step. -/
theorem capture_under_IH (P : Nat → Prop) (n : Nat)
    (ih : ∀ m, m < seed n → P m)
    (forward : ∀ {a x y}, PhysicalStep a x y → P x → P y)
    (backward : ∀ {a x y}, PhysicalStep a x y → P y → P x) :
    P (seed n) := by
  have hs : P (source n) := ih (source n) (prices n).2.1
  rcases source_path n with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hc : P (common n) :=
    forward h7 (forward h6 (forward h5 (forward h4
      (forward h3 (forward h2 (forward h1 hs))))))
  exact backward (seed_path n) hc

end EscapeCapture
