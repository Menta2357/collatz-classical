import CollatzExceptionsResidual
import K2DoubleShadow46R5Next
import OtroCilindro

namespace CollatzResidualEleven

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals

def k2Index (e : Fin 2) (s : Nat) : Nat :=
  K2DoubleShadow46R5Complement.u (K2DoubleShadow46R5Next.h e s)

def Covered65 (i : Nat) : Prop :=
  (∃ e s, i = k2Index e s) ∨ OtroCilindro.Covered i

private theorem k2_even (e : Fin 2) (s : Nat) : k2Index e s % 2 = 0 := by
  unfold k2Index K2DoubleShadow46R5Complement.u
  omega

private theorem new_monks_odd (r : Nat) : OtroCilindro.index r % 2 = 1 := by
  have parity : EncuentroAntecedentes.left (OtroCilindro.parameter r) % 2 = 1 := by
    rw [EncuentroAntecedentes.left_shape]
    omega
  change (3 * OtroCilindro.index r + 2) % 2 = 1 at parity
  omega

theorem k2_disjoint (e : Fin 2) (s : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (k2Index e s) ∧
    (¬ ∃ j, k2Index e s = K2DoubleShadow46R5Complement.selected j) ∧
    (¬ ∃ r, k2Index e s = CollatzResidualEight.monksIndex r) ∧
    (¬ OtroCilindro.Covered (k2Index e s)) := by
  obtain ⟨outside, phase⟩ := K2DoubleShadow46R5Next.disjoint e s
  refine ⟨outside, phase, ?_, ?_⟩
  · rintro ⟨r, equal⟩
    have even := k2_even e s
    rw [equal, CollatzResidualEight.monks_odd] at even
    contradiction
  · rintro ⟨r, equal⟩
    have even := k2_even e s
    rw [equal, new_monks_odd] at even
    contradiction

theorem k2_classes_disjoint (s t : Nat) : k2Index 0 s ≠ k2Index 1 t :=
  K2DoubleShadow46R5Next.classesDisjoint s t

theorem monks_disjoint (r : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (OtroCilindro.index r) ∧
    (¬ ∃ j, OtroCilindro.index r = K2DoubleShadow46R5Complement.selected j) ∧
    (¬ ∃ j, OtroCilindro.index r = CollatzResidualEight.monksIndex j) := by
  obtain ⟨outside, phase⟩ := OtroCilindro.outside_even_exclusions (OtroCilindro.parameter r)
  exact ⟨outside, phase, fun ⟨j, equal⟩ => OtroCilindro.disjoint_from_95 r j equal⟩

def Remaining65 : Prop :=
  ∀ i, LowRank i → Eligible65 i → (¬ ∃ s, i = K2Transfer16.u s) →
    (¬ ∃ h, i = K2D12LowResidual.u h) →
    (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) →
    (¬ ∃ s, i = K2DoubleShadow46R5.u s) →
    (¬ ∃ m, i = D2Row151LowResidual.index m) →
    (¬ ∃ m, i = D2Row379LowResidual.index m) →
    (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) →
    (¬ ∃ r, i = CollatzResidualEight.monksIndex r) → ¬ Covered65 i → Transfer i

theorem remaining_iff (base0 : LowResidual0) :
    CollatzResidualEight.Remaining65 ↔ Remaining65 := by
  constructor
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 _
    exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
  · intro remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95
    by_cases covered : Covered65 i
    · rcases covered with ⟨e, s, rfl⟩ | monks
      · exact K2DoubleShadow46R5Next.transferOfSmaller e s (fun j _ => base0 j)
      · exact OtroCilindro.transfer_of_covered base0 monks
    · exact remaining i rank phase noK2 noD12 noLong noShadow noRow151 noRow379 no245 no95 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (CollatzExceptionsResidual.Remaining0 ∧ Remaining65) :=
  CollatzExceptionsResidual.convergence_iff_remaining.trans
    (and_congr_right (fun rest => remaining_iff (CollatzExceptionsResidual.restore rest)))

end CollatzResidualEleven
