import Base65Odd1
import Base65Odd3

namespace CollatzResidualBase65RankOne

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Remaining0)
open CollatzResidualK2Early (Former Early)

def index (s : Nat) := 308+324*s
def Covered (i : Nat) : Prop := ∃ s, i=index s

theorem covered_iff (i : Nat) : Covered i ↔ i%81=65 ∧ (i+2)%4=2 := by
  unfold Covered index
  rw [← rankOne65Progression]
  constructor
  · rintro ⟨phase,d,odd,entry⟩
    exact ⟨phase,by omega⟩
  · rintro ⟨phase,rank⟩
    exact ⟨phase,(i+2)/2,by omega,by omega⟩

theorem transferFamily (rem : Remaining0) (s : Nat) : Transfer (308+324*s) := by
  have cases : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
  rcases cases with h|h|h|h
  · have eq : 308+324*s=K2VecinosS4.a (s/4) := by unfold K2VecinosS4.a; omega
    rw [eq]
    exact K2VecinosS4.transferFamily rem _
  · have eq : 308+324*s=632+1296*(s/4) := by omega
    rw [eq]
    exact Base65Odd1.transferFamily rem _
  · have eq : 308+324*s=CollatzResidualBase65_956.a (s/4) := by
      unfold CollatzResidualBase65_956.a
      omega
    rw [eq]
    exact CollatzResidualBase65_956.transferFamily rem _
  · have eq : 308+324*s=1280+1296*(s/4) := by omega
    rw [eq]
    exact Base65Odd3.transferFamily rem _

private theorem originalEarly (t : Nat) : Early (Base65K2.originalIndex t) :=
  ⟨18+27648*t,K2Early.originalIndex_eq t⟩

private theorem r5Early (h : Nat) : Early (K2DoubleShadow46R5Complement.u h) := by
  rw [(K2DoubleShadow46R5Complement.original h).2.1]
  exact originalEarly _

private theorem monksOdd (p : Nat) : EncuentroAntecedentes.u p % 2 = 1 := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem early_iff (s : Nat) : Early (index s) ↔ s%64=1 := by
  constructor
  · rintro ⟨p,eq⟩
    unfold index at eq
    omega
  · intro phase
    refine ⟨s/64,?_⟩
    unfold index
    omega

def LiveBefore (i : Nat) : Prop :=
  Former i ∧ ¬Early i ∧ ¬CollatzResidualBase65_956.Added i ∧ ¬K2VecinosS4.Added i

theorem odd_live_iff (s : Nat) (odd : s%2=1) :
    LiveBefore (index s) ↔ s%64≠1 := by
  constructor
  · rintro ⟨_,noEarly,_,_⟩ phase
    exact noEarly ((early_iff s).mpr phase)
  · intro phase
    have noEarly : ¬ Early (index s) := fun h => phase ((early_iff s).mp h)
    have mod8 : index s % 8 = 0 := by unfold index; omega
    obtain ⟨low,eligible⟩ := rankOne65Eligible s
    refine ⟨⟨low,eligible,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,noEarly,?_,?_⟩
    · rintro ⟨j,eq⟩
      rw [eq,K2Transfer16.producer] at noEarly
      exact noEarly (originalEarly _)
    · rintro ⟨j,eq⟩
      rw [eq] at noEarly
      exact noEarly (originalEarly (K2D12.parameter j))
    · rintro ⟨t,_,eq⟩
      exact noEarly (eq.symm ▸ originalEarly t)
    · rintro ⟨j,eq⟩
      have same : K2DoubleShadow46R5.u j=K2DoubleShadow46R5Complement.u (35+128*j) := by
        unfold K2DoubleShadow46R5.u K2DoubleShadow46R5Complement.u
        omega
      exact noEarly ((eq.trans same).symm ▸ r5Early _)
    · rintro ⟨j,eq⟩
      rw [eq] at mod8
      unfold D2Row151LowResidual.index at mod8
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at mod8
      unfold D2Row379LowResidual.index at mod8
      omega
    · rintro ⟨j,eq⟩
      exact noEarly (eq.symm ▸ r5Early (1+128*j))
    · rintro ⟨r,eq⟩
      have h := monksOdd (EncuentroAntecedentes.parameter r)
      unfold CollatzResidualEight.monksIndex at eq
      omega
    · rintro (⟨e,j,eq⟩ | ⟨r,eq⟩)
      · exact noEarly (eq.symm ▸ r5Early (K2DoubleShadow46R5Next.h e j))
      · have h := monksOdd (OtroCilindro.parameter r)
        unfold OtroCilindro.index at eq
        omega
    · rintro ⟨h,eq⟩
      exact noEarly (eq.symm ▸ r5Early h)
    · rintro ⟨r,eq⟩
      have h := monksOdd (MonksResiduoUno.parameter r)
      unfold MonksResiduoUno.index at eq
      omega
    · rintro ⟨j,eq⟩
      exact noEarly (eq.symm ▸ originalEarly (K2CogenticR26.parameter j))
    · rintro ⟨j,eq⟩
      rw [eq] at mod8
      unfold P2H0Transfer.u at mod8
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at mod8
      unfold CollatzResidualBase65_956.a at mod8
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at mod8
      unfold K2VecinosS4.a at mod8
      omega

def Remaining65 : Prop :=
  ∀ i, Former i → ¬Early i → ¬CollatzResidualBase65_956.Added i →
    ¬K2VecinosS4.Added i → ¬Covered i → Transfer i

theorem remaining_iff (rem : Remaining0) : K2VecinosS4.Remaining65 ↔ Remaining65 := by
  constructor
  · exact fun old i former noEarly no956 noS4 _ => old i former noEarly no956 noS4
  · intro next i former noEarly no956 noS4
    by_cases inLane : Covered i
    · obtain ⟨s,rfl⟩ := inLane
      exact transferFamily rem s
    · exact next i former noEarly no956 noS4 inLane

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ Remaining65) :=
  K2VecinosS4.convergence_iff_remaining.trans (and_congr_right remaining_iff)

end CollatzResidualBase65RankOne
