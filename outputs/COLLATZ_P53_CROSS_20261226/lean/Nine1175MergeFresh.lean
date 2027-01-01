import Nine1175MergeSample

namespace Nine1175Merge
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem kResidue (n : Nat) : k n%65536=33222 := by dsimp [k]; omega
theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=7270 := by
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

theorem outsideOdd1 (n v : Nat) : k n≠Nine1175Odd1.k v := by
  have a := kResidue n
  have b := Nine1175Odd1.kResidue v
  intro eq
  rw [eq] at a
  omega

theorem sampleFresh (n : Nat) : FreshMerge (k n) :=
  ⟨sampleGuard n,outsideNine16 n,outsideFour16 n,outsideOdd1 n⟩

theorem sampleAll (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) ∧
    ¬Nine1175Even.Guard (k n) ∧ ¬Nine1175OddAll.GuardOdd (k n) ∧
    FreshMerge (k n) :=
  ⟨samplePay n,notEven (k n) (sampleGuard n),notOdd (k n) (sampleGuard n),
   sampleFresh n⟩

end Nine1175Merge
