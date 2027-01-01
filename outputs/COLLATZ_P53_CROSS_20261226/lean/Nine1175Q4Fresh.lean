import Nine1175Q4Sample

namespace Nine1175Q4Port
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem kResidue (n : Nat) : k n%65536=16772 := by dsimp [k]; omega
theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=6214 := by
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

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%8=4 := by
  obtain ⟨v,eq,phase,hm⟩ := sampleGuard n
  rw [eq]
  omega

theorem outsideQ2 (n : Nat) :
    ¬∃ v, Nine1175Fast.q (k n)=2*v ∧ v%2=1 := by
  rintro ⟨v,eq,odd⟩
  have ph := qPhase n
  rw [eq] at ph
  omega

theorem outsideOddQ (n : Nat) :
    ¬∃ h b, 3*Nine1175Fast.q (k n)+1=2*(1+4^h*b) := by
  rintro ⟨h,b,eq⟩
  have ph := qPhase n
  omega

theorem outsideW6 (n : Nat) : Nine1175Fast.w (k n)≠6 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k]
  omega

theorem sampleAll (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) ∧
    ¬Shadow1175InverseNineV2.Guard (k n) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) ∧
    (¬∃ v, Nine1175Fast.q (k n)=2*v ∧ v%2=1) ∧
    (¬∃ h b, 3*Nine1175Fast.q (k n)+1=2*(1+4^h*b)) ∧
    Nine1175Fast.w (k n)≠6 :=
  ⟨samplePay n,outsideNine16 n,outsideFour16 n,outsideQ2 n,
   outsideOddQ n,outsideW6 n⟩

end Nine1175Q4Port
