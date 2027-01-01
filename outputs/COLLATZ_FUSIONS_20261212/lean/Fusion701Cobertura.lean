import Fusion701Pruned
import Base65H0Apply
import CoberturaV4Nexo

namespace Fusion701Cobertura

open TernaryBridge
open CollatzCharacterBridge

abbrev C := CoberturaV4Kernel.C

def H0Guard (u : Nat) : Prop :=
  ∃ t, u = Base65H0.seed t ∧ Base65H0.Guard (Base65H0.L t)

def Residual0 : Prop :=
  ∀ u, ¬3 ∣ (u+1) → ¬8192 ∣ (u+1) → ¬Fusion701Pruned.NeighborGuard u → P C u

def Residual65 : Prop :=
  ∀ u, u%81=65 → ¬4096 ∣ (u+1) →
    ¬(Fusion701Pruned.Odd65Guard u ∨ Fusion701Pruned.Even65Guard u ∨ H0Guard u) → P C u

theorem same_step (n : Nat) : Nexo701.F n = TerrasClock.shortcut n := by
  unfold Nexo701.F TerrasClock.shortcut
  split <;> split <;> omega

theorem stable (n : Nat) : C n ↔ C (Nexo701.F n) := by
  rw [same_step]
  exact (CoberturaV4Kernel.C_step n).symm

theorem same_transfer (u : Nat) : P C u ↔ CoberturaV4Kernel.Transfer u := by
  rfl

private theorem restore_base0 (residual : Residual0) : Fusion701.Base0 C := by
  intro u phase bound
  by_cases guard : Fusion701Pruned.NeighborGuard u
  · rcases guard with ⟨a,k,c,rfl,reserve,terminal⟩ | ⟨a,k,c,rfl,reserve,terminal⟩
    · exact (Base0Neighbors.base0_even_transfer stable a k c reserve terminal).mp
    · exact (Base0Neighbors.base0_odd_transfer stable a k c reserve terminal).mp
  · exact residual u phase bound guard

theorem transfers_of_residuals (base0 : Residual0) (base65 : Residual65) :
    ∀ u, CoberturaV4Kernel.Transfer u := by
  intro u
  apply (same_transfer u).mp
  apply Fusion701Pruned.structural_pruned stable base0
  intro v label reserve oldGuards
  by_cases h0 : H0Guard v
  · obtain ⟨t,rfl,guard⟩ := h0
    exact Base65H0.base65_guarded stable (restore_base0 base0) t guard
  · apply base65 v label reserve
    rintro (odd | even | guarded)
    · exact oldGuards (Or.inl odd)
    · exact oldGuards (Or.inr even)
    · exact h0 guarded

theorem positive_convergence_iff_residuals :
    (∀ n : Nat, 0<n → C n) ↔ (Residual0 ∧ Residual65) := by
  constructor
  · intro convergence
    exact ⟨fun u _ _ _ _ => convergence (Y u) (by unfold Y; omega),
           fun u _ _ _ _ => convergence (Y u) (by unfold Y; omega)⟩
  · rintro ⟨b0,b65⟩
    exact CoberturaV4Nexo.all_transfers_iff_positive_convergence.mp
      (transfers_of_residuals b0 b65)

end Fusion701Cobertura
