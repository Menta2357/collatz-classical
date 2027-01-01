import ShadowBase65Bounded
namespace ShadowTernaryNoReserve
open CollatzCharacterBridge.CoberturaInverted
open TailEvenCleanDirect (Clean BoundedClean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
def BoundedNZ (C a : Nat) : Prop :=
  (∀ i, i%3≠2 → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a

theorem bounded (a : Nat) : BoundedNZ (2^34) a := by
  intro pay
  apply ShadowTernaryBoundedReduction.bounded a
  intro i cl size
  rcases cl with nz|sixtyfive
  · exact pay i nz (by omega)
  · apply ShadowBase65Bounded.bounded i sixtyfive
    intro k nz bound
    exact pay k nz (by omega)

def OddNZ (i : Nat) : Prop := i%2=1 ∧ i%3≠2
def BoundedOdd (C a : Nat) : Prop :=
  (∀ i, OddNZ i → 2*i+1≤C*(2*a+1) → Transfer i) → Transfer a

theorem allOdd (a : Nat) : BoundedOdd (2^246) a := by
  intro pay
  apply bounded a
  intro i nz size
  by_cases ev : i%2=0
  · apply ShadowHistoricalAllEvenFrontier.bounded i (Or.inr ⟨ev,nz⟩)
    intro k cl bound
    exact pay k ⟨cl.1,cl.2.1⟩ (by omega)
  · exact pay i ⟨by omega,nz⟩ (by omega)
end ShadowTernaryNoReserve
