import Mer330
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Mer331
open Mer326 Mer329 Mer330
open scoped Classical

def S₁ (N : Nat) (w : Nat → ℝ) := ∑ n ∈ Finset.range N, w n
def S₂ (N : Nat) (w : Nat → ℝ) := ∑ n ∈ Finset.range N, (w n)^2

def Supported (P : Nat → Prop) (N J : Nat) (w : Nat → ℝ) : Prop :=
  ∀ n < N, w n ≠ 0 → ∃ j ≤ J, P (n+j)

def Dispersed (P : Nat → Prop) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ J N₀ : Nat, ∀ N ≥ N₀, ∃ w : Nat → ℝ,
    Supported P N J w ∧ 0<S₂ N w ∧
    (1-ε)*N*S₂ N w ≤ (S₁ N w)^2

variable {P : Nat → Prop} {N J : Nat} {w : Nat → ℝ}

theorem vanish (h : Supported P N J w) {n : Nat} (hn : n ∈ holes P 0 N J) :
    w n=0 := by
  obtain ⟨l,g⟩ := Finset.mem_filter.mp hn
  by_contra ne
  obtain ⟨j,hj,p⟩ := h n (Finset.mem_range.mp l) ne
  exact g j hj (by simpa using p)

theorem momentBound (h : Supported P N J w) :
    ((holes P 0 N J).card:ℝ)*S₂ N w + (S₁ N w)^2 ≤ N*S₂ N w := by
  let H := holes P 0 N J
  let F := Finset.range N
  let C := F \ H
  have sub : H ⊆ F := Finset.filter_subset _ _
  have fst : (∑ n ∈ C, w n) = S₁ N w := by
    apply Finset.sum_subset (Finset.sdiff_subset : C ⊆ F)
    intro n hn out
    exact vanish h (by by_contra no; exact out (Finset.mem_sdiff.mpr ⟨hn,no⟩))
  have snd : (∑ n ∈ C, (w n)^2) = S₂ N w := by
    apply Finset.sum_subset (Finset.sdiff_subset : C ⊆ F)
    intro n hn out
    have mem : n ∈ H := by by_contra no; exact out (Finset.mem_sdiff.mpr ⟨hn,no⟩)
    rw [vanish h mem]
    norm_num
  have cs := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,fst,snd] at cs
  have card : (H.card:ℝ)+C.card=N := by
    have eq : H.card+C.card=N := by
      rw [Nat.add_comm,Finset.card_sdiff_add_card_eq_card sub,Finset.card_range]
    exact_mod_cast eq
  calc
    _ ≤ (H.card:ℝ)*S₂ N w + C.card*S₂ N w := add_le_add le_rfl cs
    _ = _ := by rw [←add_mul,card]

theorem few (d : Dispersed P) : FewHoles P := by
  intro ε pos
  obtain ⟨J,M,g⟩ := d ε pos
  refine ⟨J,M,?_⟩
  intro N hn
  obtain ⟨w,h,s,b⟩ := g N hn
  by_contra! e
  linarith only [momentBound h,b,mul_lt_mul_of_pos_right e s]

theorem full (inv : Invariant P) (d : Dispersed P) : NaturalFull P :=
  sufficient inv (few d)

theorem hitsFull (d : Dispersed HitsOne) : NaturalFull HitsOne :=
  full hitsInvariant d

end Mer331
