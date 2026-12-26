import Nine1175Q8Sample

namespace Nine1175Q8H3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem kResidue (n : Nat) : k n%65536=25512 := by dsimp [k]; omega
theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=14982 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k]; omega

theorem outsideNine16 (n : Nat) : ¬Shadow1175InverseNineV2.Guard (k n) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (n : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%16=8 := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k]
  omega

theorem outsideQ4 (n : Nat) : ¬Nine1175Q4Port.Guard (k n) := by
  rintro ⟨z,eq,phase,hm⟩
  have ph := qPhase n
  rw [eq] at ph
  omega

theorem outsideQ2 (n : Nat) :
    ¬∃ z, Nine1175Fast.q (k n)=2*z ∧ z%2=1 := by
  rintro ⟨z,eq,odd⟩
  have ph := qPhase n
  rw [eq] at ph
  omega

theorem sampleAll (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) ∧
    ¬Shadow1175InverseNineV2.Guard (k n) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) ∧
    ¬Nine1175Q4Port.Guard (k n) ∧
    (¬∃ z, Nine1175Fast.q (k n)=2*z ∧ z%2=1) :=
  ⟨samplePay n,outsideNine16 n,outsideFour16 n,outsideQ4 n,outsideQ2 n⟩

end Nine1175Q8H3
