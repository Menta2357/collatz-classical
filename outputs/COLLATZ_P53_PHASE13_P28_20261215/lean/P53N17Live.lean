import P53N17Selector

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U)
open P53Flex (a)

set_option maxHeartbeats 3000000

private theorem live341 {i : Nat} (phase : i%2048=341) (hs : P53Three.Safe i) :
    U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

/-- This progression is in U and avoids the old N17 odd branch and all
    three earlier even branches. Its phase remains after removing 3 mod 32. -/
theorem live4 (t : Nat) :
    U (a (17+128*(4+27648*t))) ∧
    a (17+128*(4+27648*t))%32 ≠ 3 ∧
    (4+27648*t)%1024=4 ∧
    (4+27648*t)%512=4 := by
  refine ⟨live341 (P53Flex.phase341 _) ?_, ?_, by omega, by omega⟩
  · rw [show a (17+128*(4+27648*t))=17779029+115964116992*t by unfold a; omega]
    exact P53Three.affineSafe 17779029 115964116992 t (by unfold P53Three.AffineSafe; decide)
  · have hp := P53Flex.phase341 (17+128*(4+27648*t))
    omega

theorem example4 (ih : IH 17779029) : Transfer 17779029 := by
  exact n17mod128 4 ih

end P53N17
