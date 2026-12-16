import Dynamics

namespace CollatzBandExit

/-- The classes certified by the direct `1 mod 4` step and the new
`11 mod 32` three-return argument.  This is a static modular cover, not
a claim that the complement fails to descend. -/
def modularCovered (n : ℕ) : Prop := n % 4 = 1 ∨ n % 32 = 11

def coveredOddResidues : Finset ℕ := {1, 5, 9, 11, 13, 17, 21, 25, 29}

def residualOddResidues : Finset ℕ := {3, 7, 15, 19, 23, 27, 31}

/-- Exact membership of the certified static residue classes. -/
theorem modularCovered_iff_residue (n : ℕ) :
    modularCovered n ↔ n % 32 ∈ coveredOddResidues := by
  have hf : ∀ r : Fin 32,
      (r.val % 4 = 1 ∨ r.val = 11) ↔ r.val ∈ coveredOddResidues := by decide
  simpa only [modularCovered, Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32)] using
    hf ⟨n % 32, Nat.mod_lt _ (by decide)⟩

/-- Exact complement among odd inputs.  Members of the complement may
still descend; only these two certificates do not settle them. -/
theorem odd_not_modularCovered_iff (n : ℕ) :
    (n % 2 = 1 ∧ ¬ modularCovered n) ↔
      n % 32 ∈ residualOddResidues := by
  have hf : ∀ r : Fin 32,
      (r.val % 2 = 1 ∧ ¬(r.val % 4 = 1 ∨ r.val = 11)) ↔
        r.val ∈ residualOddResidues := by decide
  simpa only [modularCovered, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32)] using
    hf ⟨n % 32, Nat.mod_lt _ (by decide)⟩

/-- The same complement as an explicit list, independent of set notation. -/
theorem odd_not_modularCovered_iff_explicit (n : ℕ) :
    (n % 2 = 1 ∧ ¬ modularCovered n) ↔
      n % 32 = 3 ∨ n % 32 = 7 ∨ n % 32 = 15 ∨
      n % 32 = 19 ∨ n % 32 = 23 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  simpa only [residualOddResidues, Finset.mem_insert, Finset.mem_singleton] using
    odd_not_modularCovered_iff n

theorem coveredOddResidues_card : coveredOddResidues.card = 9 := by decide

theorem residualOddResidues_card : residualOddResidues.card = 7 := by decide

/-- The odd residue classes divide into exactly the covered and residual
sets.  These finite cardinalities are not a percentage of Collatz solved. -/
theorem odd_modular_partition (n : ℕ) (hodd : n % 2 = 1) :
    (n % 32 ∈ coveredOddResidues) ∨ (n % 32 ∈ residualOddResidues) := by
  by_cases h : modularCovered n
  · exact Or.inl ((modularCovered_iff_residue n).mp h)
  · exact Or.inr ((odd_not_modularCovered_iff n).mp ⟨hodd, h⟩)

/-- `1` is in the static modular cover, but must be excluded from any
strict descent statement. -/
theorem one_modularCovered : modularCovered 1 := by
  exact Or.inl (by decide)

/-- A separate cover adding the two-return `3 mod 16` and three-return
`23 mod 32` certificates.  The smaller baseline cover remains unchanged. -/
def expandedModularCovered (n : ℕ) : Prop :=
  modularCovered n ∨ n % 16 = 3 ∨ n % 32 = 23

def expandedCoveredOddResidues : Finset ℕ :=
  {1, 3, 5, 9, 11, 13, 17, 19, 21, 23, 25, 29}

def expandedResidualOddResidues : Finset ℕ := {7, 15, 27, 31}

theorem expandedModularCovered_iff_residue (n : ℕ) :
    expandedModularCovered n ↔ n % 32 ∈ expandedCoveredOddResidues := by
  have hf : ∀ r : Fin 32,
      ((r.val % 4 = 1 ∨ r.val = 11) ∨ r.val % 16 = 3 ∨ r.val = 23) ↔
        r.val ∈ expandedCoveredOddResidues := by decide
  simpa only [expandedModularCovered, modularCovered,
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32),
    Nat.mod_mod_of_dvd n (by decide : 16 ∣ 32)] using
    hf ⟨n % 32, Nat.mod_lt _ (by decide)⟩

theorem odd_not_expandedModularCovered_iff (n : ℕ) :
    (n % 2 = 1 ∧ ¬ expandedModularCovered n) ↔
      n % 32 ∈ expandedResidualOddResidues := by
  have hf : ∀ r : Fin 32,
      (r.val % 2 = 1 ∧ ¬((r.val % 4 = 1 ∨ r.val = 11) ∨
        r.val % 16 = 3 ∨ r.val = 23)) ↔ r.val ∈ expandedResidualOddResidues := by
    decide
  simpa only [expandedModularCovered, modularCovered,
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 32),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32),
    Nat.mod_mod_of_dvd n (by decide : 16 ∣ 32)] using
    hf ⟨n % 32, Nat.mod_lt _ (by decide)⟩

theorem odd_not_expandedModularCovered_iff_explicit (n : ℕ) :
    (n % 2 = 1 ∧ ¬ expandedModularCovered n) ↔
      n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31 := by
  simpa only [expandedResidualOddResidues, Finset.mem_insert, Finset.mem_singleton] using
    odd_not_expandedModularCovered_iff n

theorem expandedCoveredOddResidues_card : expandedCoveredOddResidues.card = 12 := by
  decide

theorem expandedResidualOddResidues_card : expandedResidualOddResidues.card = 4 := by
  decide

theorem odd_expanded_modular_partition (n : ℕ) (hodd : n % 2 = 1) :
    (n % 32 ∈ expandedCoveredOddResidues) ∨
      (n % 32 ∈ expandedResidualOddResidues) := by
  by_cases h : expandedModularCovered n
  · exact Or.inl ((expandedModularCovered_iff_residue n).mp h)
  · exact Or.inr ((odd_not_expandedModularCovered_iff n).mp ⟨hodd, h⟩)

end CollatzBandExit
