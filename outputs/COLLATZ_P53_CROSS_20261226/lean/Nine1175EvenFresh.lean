import Nine1175EvenSample

namespace Nine1175Even
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem seed597153 (t : Nat) :
    bSample t=597153+8192*(81237109128217070427+109418989131512359209*t) := by
  dsimp [bSample]
  omega

theorem kResidue (t : Nat) : kSample t%65536=48582 := by
  dsimp [kSample]
  omega

theorem wResidue (t : Nat) : Nine1175Fast.w (kSample t)%65536=56422 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,kSample]
  omega

theorem outsideNine16 (t : Nat) : ¬Shadow1175InverseNineV2.Guard (kSample t) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (t : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (kSample t)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem sampleAll (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (kSample t))) ∧
    ¬Shadow1175InverseNineV2.Guard (kSample t) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (kSample t)) ∧
    (¬∃ h b, 3*Nine1175Fast.q (kSample t)+1=2*(1+4^h*b)) :=
  ⟨samplePay t,outsideNine16 t,outsideFour16 t,
   outsideOddQ (kSample t) (sampleGuard t)⟩

end Nine1175Even
