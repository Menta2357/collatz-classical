import Lean

namespace SelectorCierre
/-- Each still-open leaf must be a live obligation of smaller rank.
    A terminal certificate is the case in which the step ignores its IH. -/
theorem close_all {I : Type} (live P : I → Prop) (rank : I → Nat)
    (step : ∀ i, live i → (∀ j, live j → rank j < rank i → P j) → P i) :
    ∀ i, live i → P i := by
  have aux : ∀ n : Nat, ∀ i, rank i = n → live i → P i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i eq li
      exact step i li (fun j lj down => ih (rank j) (by omega) j rfl lj)
  exact fun i li => aux (rank i) i rfl li

/-- A useful exact test: every possible failed obligation either discharges,
    or yields an admissible failed leaf of smaller rank. -/
theorem failed_leaf {I : Type} (live P : I → Prop) (rank : I → Nat)
    (extract : ∀ i, live i → ¬P i → ∃ j, live j ∧ rank j < rank i ∧ ¬P j) :
    ∀ i, live i → P i := by
  apply close_all live P rank
  intro i hi smaller
  apply Classical.byContradiction
  intro fail
  obtain ⟨j,hj,hdown,hfail⟩ := extract i hi fail
  exact hfail (smaller j hj hdown)

def covered (k n : Nat) : Prop := n % (2^k) + 1 ≠ 2^k

private theorem scale (n : Nat) : n+1 < 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega, Nat.pow_succ]
    omega

/-- A positive integer has a zero somewhere in its binary expansion. -/
theorem every_input : ∀ n : Nat, ∃ k, covered k n := by
  intro n
  have h := scale n
  refine ⟨n+2, ?_⟩
  unfold covered
  rw [Nat.mod_eq_of_lt (by omega : n<2^(n+2))]
  omega

/-- The nested all-ones cylinders defeat any uniform depth, even restricted
    to positive integers. This is a countermodel to a proposed inference,
    not a counterexample to Collatz. -/
theorem no_cutoff : ¬ ∃ k, ∀ n : Nat, 0<n → covered k n := by
  rintro ⟨k, hk⟩
  by_cases z : k=0
  · have hh := hk 1 (by decide)
    subst k
    exact hh (by decide)
  · have pow : 1 < 2^k := by
      cases k with
      | zero => contradiction
      | succ k =>
        rw [Nat.pow_succ]
        have hp : 0 < 2^k := Nat.pow_pos (by decide)
        omega
    have hh := hk (2^k-1) (by omega)
    unfold covered at hh
    rw [Nat.mod_eq_of_lt (by omega : 2^k-1<2^k)] at hh
    exact hh (by omega)
end SelectorCierre
