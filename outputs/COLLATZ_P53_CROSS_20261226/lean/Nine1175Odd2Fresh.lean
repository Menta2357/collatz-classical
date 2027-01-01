import Nine1175Odd2

namespace Nine1175OddAll
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem kResidue (n : Nat) : k2 n%65536=28102 := by dsimp [k2]; omega
theorem wResidue (n : Nat) : Nine1175Fast.w (k2 n)%65536=56422 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k2]; omega

theorem outsideNine16 (n : Nat) : ¬Shadow1175InverseNineV2.Guard (k2 n) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (n : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k2 n)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem outsideOdd1 (n : Nat) (v : Nat) : k2 n≠Nine1175Odd1.k v := by
  have a := kResidue n
  have b := Nine1175Odd1.kResidue v
  intro eq
  rw [eq] at a
  omega

theorem sampleFresh (n : Nat) : FreshOdd (k2 n) :=
  ⟨sampleGuard n,outsideNine16 n,outsideFour16 n,outsideOdd1 n⟩

theorem sampleAll (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k2 n))) ∧
    ¬Nine1175Even.Guard (k2 n) ∧ FreshOdd (k2 n) :=
  ⟨payFresh (k2 n) (sampleFresh n),notEven (k2 n) (sampleGuard n),sampleFresh n⟩

end Nine1175OddAll
