import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/- A consumer of a localized bound, not a proof of the bound.
   G describes a property of the original start, independent of the window. -/
namespace CollatzFusions.LocalFifths
open Finset

variable (G : ℕ → Prop) [DecidablePred G]

def originals (N : ℕ) := (range N).filter G
def window (N : ℕ) := (range N).filter (fun n => N < 5*n ∧ G n)

theorem disjoint (N : ℕ) : Disjoint (originals G (N/5)) (window G N) := by
  refine disjoint_left.mpr ?_
  intro n hn hw
  have hn' := mem_range.mp (mem_filter.mp hn).1
  have hw' := (mem_filter.mp hw).2.1
  omega

theorem split_le (N : ℕ) :
    (originals G (N/5)).card + (window G N).card ≤ (originals G N).card := by
  rw [← card_union_of_disjoint (disjoint G N)]
  apply card_le_card
  intro n h
  rcases mem_union.mp h with h | h
  · obtain ⟨le, good⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp le)
      (Nat.div_le_self N 5)), good⟩
  · obtain ⟨le, _, good⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨le, good⟩

/-- All starts are counted once. A depth k with N < 5^k costs at most k
    originals in the resulting lower bound, including rounding losses. -/
theorem count_bound (D : ℕ) (hd : 0 < D)
    (localized : ∀ M : ℕ, M / D ≤ (window G M).card)
    (k N : ℕ) (depth : N < 5^k) :
    5*N ≤ 4*(D*((originals G N).card+k)) := by
  induction k generalizing N with
  | zero =>
    rw [Nat.pow_zero] at depth
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at depth
    have prev := ih (N/5) (by omega)
    have add := Nat.mul_le_mul_left D (split_le G N)
    have win := Nat.mul_le_mul_left D (localized N)
    have qr := Nat.div_add_mod N D
    have rem := Nat.mod_lt N hd
    rw [Nat.mul_add] at add prev
    rw [Nat.mul_add D, Nat.mul_succ]
    omega

end CollatzFusions.LocalFifths
