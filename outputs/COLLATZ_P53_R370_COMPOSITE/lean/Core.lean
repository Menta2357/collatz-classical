import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace Debit
open scoped Classical
noncomputable def C (n v : ℕ) (p : ℕ → Prop) : ℚ :=
  (((Finset.range (2^n)).filter fun u => p (u+2^n*v)).card : ℚ)
theorem cover {p q r : ℕ → Prop} {n v : ℕ} {a b : ℚ}
    (h : ∀ w, p w → q w ∨ r w) (x : C n v q ≤ a) (y : C n v r ≤ b) :
    C n v p ≤ a+b := by
  apply le_trans _ (add_le_add x y)
  unfold C
  have hh : ((Finset.range (2^n)).filter fun u => p (u+2^n*v)) ⊆
      ((Finset.range (2^n)).filter fun u => q (u+2^n*v)) ∪
      ((Finset.range (2^n)).filter fun u => r (u+2^n*v)) := by
    intro u hu
    simp only [Finset.mem_filter,Finset.mem_union] at *
    exact (h _ hu.2).imp (fun z=>⟨hu.1,z⟩) (fun z=>⟨hu.1,z⟩)
  exact_mod_cast (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
theorem atom {p : ℕ → Prop} {n v k : ℕ} (hk : k≤n)
    (h : ∀ x y, p x → p y → x ≡ y [MOD 2^k]) :
    C n v p ≤ (2:ℚ)^n / 2^k := by
  have b : ((Finset.range (2^n)).filter fun u => p (u+2^n*v)).card ≤
      (Finset.range (2^(n-k))).card := by
    apply Finset.card_le_card_of_injOn (fun u=>u/2^k)
    · intro u hu
      rw [Finset.mem_range,Nat.div_lt_iff_lt_mul (by positivity : 0<2^k),←pow_add,Nat.sub_add_cancel hk]
      exact (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    · intro u hu w hw eq
      have hh := Nat.ModEq.add_right_cancel' (2^n*v) (h _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2)
      change u/2^k=w/2^k at eq
      unfold Nat.ModEq at hh
      have z := Nat.mod_add_div u (2^k)
      rw [eq,hh,Nat.mod_add_div] at z
      exact z.symm
  rw [Finset.card_range] at b
  rw [le_div_iff₀ (by positivity)]
  have he : 2^(n-k)*(2:ℕ)^k = 2^n := by rw [←pow_add,Nat.sub_add_cancel hk]
  unfold C
  exact_mod_cast (Nat.mul_le_mul_right (2^k) b).trans_eq he
end Debit
