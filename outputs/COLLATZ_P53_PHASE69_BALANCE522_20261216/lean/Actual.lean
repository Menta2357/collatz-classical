import Proof
import CollatzResidualBase0Rank0P53Phase39_677

namespace SelectorCierre
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase39_677 (Prior Added Remaining0 exterior convergence_iff_remaining)

def Live (i : Nat) : Prop := P53Weighted.Need i ∧ ¬ (Prior i ∨ Added i)

def CompleteSelector (rank : Nat → Nat) : Prop :=
  ∀ i, Live i → (∀ j, Live j → rank j < rank i → Transfer j) → Transfer i

theorem pointwise_remaining :
    (∀ i, Live i → Transfer i) ↔ Remaining0 := by
  constructor
  · intro step i p nf n443 n205 n343 n38 notRem
    have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
      apply notRem
      repeat' first | exact h | apply Or.inl
    exact step i ⟨⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
      fun h => noPrior (Or.inl h)⟩,notRem⟩
  · intro rem i hl
    obtain ⟨need,notRem⟩ := hl
    exact exterior rem i need (fun h => notRem (Or.inl h))
      (fun h => notRem (Or.inr (Or.inl h))) (fun h => notRem (Or.inr (Or.inr h)))

theorem collatz_iff_selector (rank : Nat → Nat) :
    (∀ n : Nat, 0 < n → Converges n) ↔ CompleteSelector rank := by
  constructor
  · intro all i live _
    exact pointwise_remaining.mpr (convergence_iff_remaining.mp all) i live
  · intro step
    exact convergence_iff_remaining.mpr (pointwise_remaining.mp (close_all Live Transfer rank step))
end SelectorCierre
