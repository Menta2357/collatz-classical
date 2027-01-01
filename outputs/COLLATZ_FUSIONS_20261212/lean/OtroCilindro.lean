import EncuentroAntecedentes
import K2DoubleShadow46R5Complement

namespace OtroCilindro

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open EncuentroAntecedentes (u w left right left_shape right_shape)
open FuenteEtiquetada (Book)

def parameter (r : Nat) := 43 + 2^25*r
def index (r : Nat) := u (parameter r)
def sourceIndex (r : Nat) := w (parameter r)
def common (r : Nat) := 192346257287 + 3^36*r

theorem index_domains (r : Nat) :
    LowRank (index r) ∧ Eligible65 (index r) ∧
      LowRank (sourceIndex r) ∧ Eligible0 (sourceIndex r) := by
  obtain ⟨rank, guard, _, sourceRank, sourceGuard⟩ :=
    EncuentroAntecedentes.index_domains (parameter r)
  exact ⟨rank, guard, sourceRank, sourceGuard⟩

theorem source_is_smaller (r : Nat) : sourceIndex r < index r := by
  unfold sourceIndex index w u DescensoPosterior.lateIndex DescensoPosterior.originalIndex
    Base65H0.seed Base65Nexo.seed
  omega

theorem disjoint_from_95 (r s : Nat) :
    index r ≠ u (EncuentroAntecedentes.parameter s) := by
  intro same
  have leftSame : left (parameter r) = left (EncuentroAntecedentes.parameter s) :=
    congrArg X same
  rw [left_shape, left_shape] at leftSame
  unfold parameter EncuentroAntecedentes.parameter at leftSame
  omega

private theorem original_odd (p : Nat) : u p % 2 = 1 := by
  unfold u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem outside_even_exclusions (p : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (u p) ∧
      (¬ ∃ j, u p = K2DoubleShadow46R5Complement.selected j) := by
  have odd := original_odd p
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨j, equal⟩
    rw [equal] at odd
    unfold K2Transfer16.u at odd
    omega
  · rintro ⟨j, equal⟩
    rw [equal, K2D12LowResidual.u_value] at odd
    omega
  · intro member
    obtain ⟨j, equal⟩ := (K2LongParameter.family_iff_parameter _).mpr member
    rw [equal] at odd
    unfold K2LongLowResidual.U at odd
    omega
  · rintro ⟨j, equal⟩
    rw [equal] at odd
    unfold K2DoubleShadow46R5.u at odd
    omega
  · rintro ⟨j, equal⟩
    rw [equal] at odd
    unfold D2Row151LowResidual.index at odd
    omega
  · rintro ⟨j, equal⟩
    rw [equal] at odd
    unfold D2Row379LowResidual.index at odd
    omega
  · rintro ⟨j, equal⟩
    rw [equal] at odd
    unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at odd
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem left_at_43 :
    Book 44878113921023 192346257287 57 31 186810010801021483 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

private theorem right_at_43 : Book 2398907702372 192346257287 29 16 699813532 := by
  unfold Book
  decide

theorem left_book (r : Nat) :
    Book (left (parameter r)) (common r) 57 31 186810010801021483 := by
  rw [show left (parameter r) = 44878113921023 + 2^57*(3^5*r) by
      rw [left_shape]; unfold parameter; omega,
    show common r = 192346257287 + 3^31*(3^5*r) by unfold common; omega]
  exact Base65K2.liftBook left_at_43 _

theorem right_book (r : Nat) :
    Book (right (parameter r)) (common r) 29 16 699813532 := by
  rw [show right (parameter r) = 2398907702372 + 2^29*(3^20*r) by
      rw [right_shape]; unfold parameter; omega,
    show common r = 192346257287 + 3^16*(3^20*r) by unfold common; omega]
  exact Base65K2.liftBook right_at_43 _

theorem common_is_smaller (r : Nat) :
    0 < common r ∧ common r < left (parameter r) ∧ common r < right (parameter r) := by
  rw [left_shape, right_shape]
  unfold common parameter
  exact ⟨by omega, by omega, by omega⟩

theorem antecedents_iff (r : Nat) :
    Converges (left (parameter r)) ↔ Converges (right (parameter r)) := by
  have hx := converges_shift (left (parameter r)) 57
  have hy := converges_shift (right (parameter r)) 29
  rw [(left_book r).1] at hx
  rw [(right_book r).1] at hy
  exact hx.symm.trans hy

theorem original_book (r : Nat) :
    Book (Y (index r)) (Y (sourceIndex r)) 28 15 289741037 := by
  have phase : 2048 * (16 * parameter r) = 32768 * parameter r := by omega
  have book := DescensoPosterior.original_to_late (16 * parameter r)
  rw [phase, (DescensoPosterior.index_books _).1, DescensoPosterior.lateLabel_index] at book
  exact book

theorem transfer_local (r : Nat)
    (smaller : ∀ i, i < index r → LowRank i → Eligible0 i → Transfer i) :
    Transfer (index r) := by
  obtain ⟨_, _, rank, guard⟩ := index_domains r
  intro start
  have sourceConverges :=
    smaller (sourceIndex r) (source_is_smaller r) rank guard ((antecedents_iff r).mp start)
  have history := converges_shift (Y (index r)) 28
  rw [(original_book r).1] at history
  exact history.mp sourceConverges

def Covered (i : Nat) : Prop := ∃ r, i = index r

theorem transfer_of_covered (base0 : LowResidual0) {i : Nat} (covered : Covered i) :
    Transfer i := by
  obtain ⟨r, rfl⟩ := covered
  exact transfer_local r (fun i _ => base0 i)

#print axioms index_domains
#print axioms source_is_smaller
#print axioms disjoint_from_95
#print axioms outside_even_exclusions
#print axioms left_book
#print axioms right_book
#print axioms original_book
#print axioms transfer_local
#print axioms transfer_of_covered

end OtroCilindro
