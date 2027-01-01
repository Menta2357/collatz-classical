import Nine1175Odd1

namespace Nine1175Odd1
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem kResidue (n : Nat) : k n%65536=454 := by dsimp [k]; omega
theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=7270 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k]
  omega

theorem outsideNine16 (n : Nat) : ¬Shadow1175InverseNineV2.Guard (k n) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (n : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem outsideEven (n : Nat) : ¬Nine1175Even.Guard (k n) := by
  rintro ⟨v,ls,eq,odd,derivesEven⟩
  have ds := OddK16.separateWords (derives n) derivesEven
  exact ds (by rw [equation n] at eq; omega)

theorem outsideOddQ (n : Nat) :
    ¬∃ h b, 3*Nine1175Fast.q (k n)+1=2*(1+4^h*b) := by
  rintro ⟨h,b,eq⟩
  rw [equation] at eq
  omega

theorem all (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) ∧
    ¬Shadow1175InverseNineV2.Guard (k n) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) ∧
    ¬Nine1175Even.Guard (k n) ∧
    (¬∃ h b, 3*Nine1175Fast.q (k n)+1=2*(1+4^h*b)) :=
  ⟨pay n,outsideNine16 n,outsideFour16 n,outsideEven n,outsideOddQ n⟩

end Nine1175Odd1
