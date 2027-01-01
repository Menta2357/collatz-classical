import CollatzResidualEleven

namespace MonksResiduoUno

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open EncuentroAntecedentes (u w left right left_shape right_shape)
open FuenteEtiquetada (Book)

def parameter (r : Nat) := 89 + 2^52*r
def index (r : Nat) := u (parameter r)
def sourceIndex (r : Nat) := w (parameter r)
def common (r : Nat) := 14187078479 + 3^50*r

theorem parameter_phase (r : Nat) : parameter r % 8 = 1 ∧ parameter r % 2^52 = 89 := by
  unfold parameter
  exact ⟨by omega, by omega⟩

theorem parameter_iff {p : Nat} :
    p % 2^52 = 89 ↔ ∃ r, p = parameter r := by
  constructor
  · intro phase
    refine ⟨p / 2^52, ?_⟩
    unfold parameter
    omega
  · rintro ⟨r, rfl⟩
    exact (parameter_phase r).2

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

private theorem same_index_same_parameter {p q : Nat} (same : u p = u q) : p = q := by
  have step : left p = left q := congrArg X same
  rw [left_shape, left_shape] at step
  omega

private theorem not_covered65 (r : Nat) : ¬ CollatzResidualEleven.Covered65 (index r) := by
  rintro (⟨e, s, same⟩ | ⟨s, same⟩)
  · have oddLeft := left_shape (parameter r)
    have odd : index r % 2 = 1 := by
      change 3 * index r + 2 = _ at oddLeft
      omega
    rw [same] at odd
    unfold CollatzResidualEleven.k2Index K2DoubleShadow46R5Complement.u at odd
    omega
  · have samePhase : parameter r % 8 = OtroCilindro.parameter s % 8 :=
      congrArg (fun p : Nat => p % 8) (same_index_same_parameter same)
    rw [(parameter_phase r).1] at samePhase
    unfold OtroCilindro.parameter at samePhase
    omega

theorem outside_eleven (r : Nat) :
    K2DoubleShadow46R5Complement.OutsideSix (index r) ∧
      (¬ ∃ j, index r = K2DoubleShadow46R5Complement.selected j) ∧
      (¬ ∃ j, index r = CollatzResidualEight.monksIndex j) ∧
      ¬ CollatzResidualEleven.Covered65 (index r) := by
  obtain ⟨outside, no245⟩ := OtroCilindro.outside_even_exclusions (parameter r)
  refine ⟨outside, no245, ?_, not_covered65 r⟩
  rintro ⟨j, same⟩
  have samePhase : parameter r % 8 = EncuentroAntecedentes.parameter j % 8 :=
    congrArg (fun p : Nat => p % 8) (same_index_same_parameter same)
  rw [(parameter_phase r).1] at samePhase
  unfold EncuentroAntecedentes.parameter at samePhase
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem left_at_89 :
    Book 92887258355711 14187078479 84 45 13647159167782134175780691 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem right_at_89 :
    Book 4965181021508 14187078479 56 30 50858245017778652 := by
  unfold Book
  exact ⟨by decide, by decide, by decide⟩

theorem left_book (r : Nat) :
    Book (left (parameter r)) (common r) 84 45 13647159167782134175780691 := by
  rw [show left (parameter r) = 92887258355711 + 2^84*(3^5*r) by
      rw [left_shape]; unfold parameter; omega,
    show common r = 14187078479 + 3^45*(3^5*r) by unfold common; omega]
  exact Base65K2.liftBook left_at_89 _

theorem right_book (r : Nat) :
    Book (right (parameter r)) (common r) 56 30 50858245017778652 := by
  rw [show right (parameter r) = 4965181021508 + 2^56*(3^20*r) by
      rw [right_shape]; unfold parameter; omega,
    show common r = 14187078479 + 3^30*(3^20*r) by unfold common; omega]
  exact Base65K2.liftBook right_at_89 _

theorem common_is_smaller (r : Nat) :
    0 < common r ∧ common r < left (parameter r) ∧ common r < right (parameter r) := by
  rw [left_shape, right_shape]
  unfold common parameter
  exact ⟨by omega, by omega, by omega⟩

theorem antecedents_iff (r : Nat) :
    Converges (left (parameter r)) ↔ Converges (right (parameter r)) := by
  have hx := converges_shift (left (parameter r)) 84
  have hy := converges_shift (right (parameter r)) 56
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
  have reached :=
    smaller (sourceIndex r) (source_is_smaller r) rank guard ((antecedents_iff r).mp start)
  have history := converges_shift (Y (index r)) 28
  rw [(original_book r).1] at history
  exact history.mp reached

def Covered (i : Nat) : Prop := ∃ r, i = index r

theorem transfer_of_covered (base0 : LowResidual0) {i : Nat} (covered : Covered i) :
    Transfer i := by
  obtain ⟨r, rfl⟩ := covered
  exact transfer_local r (fun i _ => base0 i)

#print axioms parameter_iff
#print axioms index_domains
#print axioms source_is_smaller
#print axioms outside_eleven
#print axioms left_book
#print axioms right_book
#print axioms original_book
#print axioms transfer_local
#print axioms transfer_of_covered

end MonksResiduoUno
