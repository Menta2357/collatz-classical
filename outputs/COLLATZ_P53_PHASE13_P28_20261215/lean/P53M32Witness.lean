import P53M32Equiv

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

private theorem live {i : Nat} (hs : P53Three.Safe i)
    (phase : i%2048=99 ∨ i%2048=7) : U i := by
  apply P53Three.uOfSafe hs
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    cases pre <;> omega
  · rintro ⟨_,_,_,_,_,row,_,_,_⟩
    cases row <;> unfold A11Favorable.a at phase <;> omega

/-- The witness 3 from the parent is among the now discharged obligations. -/
theorem fresh3 : U 3 ∧ ¬V 3 := by
  refine ⟨⟨⟨P53Three.pending3.1, ?_⟩, P53Three.pending3.2⟩, ?_⟩
  · unfold P53Block1365.Block
    decide
  · exact fun h => h.2 (by decide)

/-- An infinite family that was outside the narrower 3 mod 64 case. -/
theorem fresh99 (t : Nat) :
    U (99+55296*t) ∧ ¬V (99+55296*t) ∧ (99+55296*t)%64=35 := by
  have hs := P53Three.affineSafe 99 55296 t (by unfold P53Three.AffineSafe; decide)
  refine ⟨live hs (Or.inl (by omega)), ?_, by omega⟩
  intro hv
  exact hv.2 (by omega)

/-- An explicit index still in the restricted domain. -/
theorem retained7 : V 7 := by
  exact ⟨live (by unfold P53Three.Safe; decide) (Or.inr (by decide)), by decide⟩

end P53M32
