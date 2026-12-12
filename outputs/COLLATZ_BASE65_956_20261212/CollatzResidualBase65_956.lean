import CollatzResidualK2Early

namespace CollatzResidualBase65_956

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)
open CollatzResidualK2Early (Former Early)

def a (j : Nat) := 956+1296*j
def v (j : Nat) := 1275+1728*j
def A (j : Nat) := 2153+2916*j
def B (j : Nat) := 4844+6561*j

theorem leftX (j : Nat) : Path (X (a j)) 2 (A j) 1 2 "EO" := by
  have book : Path 2870 2 2153 1 2 "EO" := by unfold Path; decide +kernel
  rw [show X (a j) = 2870+3888*j by unfold X a; omega,
      show A j = 2153+2916*j by rfl]
  exact liftAffine (z:=972) book (by decide) (by decide) j

theorem rightX (j : Nat) : Path (X (v j)) 4 (A j) 2 5 "OOEE" := by
  have book : Path 3827 4 2153 2 5 "OOEE" := by unfold Path; decide +kernel
  rw [show X (v j) = 3827+5184*j by unfold X v; omega,
      show A j = 2153+2916*j by rfl]
  exact liftAffine (z:=324) book (by decide) (by decide) j

theorem leftY (j : Nat) : Path (Y (a j)) 4 (B j) 1 8 "EEEO" := by
  have book : Path 25832 4 4844 1 8 "EEEO" := by unfold Path; decide +kernel
  rw [show Y (a j) = 25832+34992*j by unfold Y a; omega,
      show B j = 4844+6561*j by rfl]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem rightY (j : Nat) : Path (Y (v j)) 6 (B j) 2 11 "OEEOEE" := by
  have book : Path 34445 6 4844 2 11 "OEEOEE" := by unfold Path; decide +kernel
  rw [show Y (v j) = 34445+46656*j by unfold Y v; omega,
      show B j = 4844+6561*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem source (rem : Remaining0) (j : Nat) : Transfer (v j) := by
  apply outside rem
  · exact ⟨0, v j+2, by decide, by unfold v; omega, by simp⟩
  · unfold v
    refine ⟨by omega, by omega, ?_⟩
    rintro (⟨k,_,_,eq,_,_⟩ | ⟨k,_,_,eq,_,_⟩) <;> omega
  · unfold v
    omega

theorem transferFamily (rem : Remaining0) (j : Nat) : Transfer (a j) := by
  intro hx
  have ha0 := (converges_shift _ 2).mpr hx
  have ha : Converges (A j) := by rwa [(leftX j).1] at ha0
  have hv : Converges (X (v j)) :=
    (converges_shift _ 4).mp (by rwa [(rightX j).1])
  have hb0 := (converges_shift _ 6).mpr (source rem j hv)
  have hb : Converges (B j) := by rwa [(rightY j).1] at hb0
  exact (converges_shift _ 4).mp (by rwa [(leftY j).1])

theorem row151_iff (j : Nat) :
    (∃ m, a j = D2Row151LowResidual.index m) ↔ j % 128 = 23 := by
  constructor
  · rintro ⟨m, eq⟩
    unfold a D2Row151LowResidual.index at eq
    omega
  · intro phase
    refine ⟨j/128, ?_⟩
    unfold a D2Row151LowResidual.index
    omega

private theorem notEarly (j : Nat) : ¬ Early (a j) := by
  rintro ⟨p, eq⟩
  unfold a at eq
  omega

private theorem notR5 (j : Nat) : ¬ CollatzResidualR5Shadow32.CoveredR5 (a j) := by
  rintro ⟨h, eq⟩
  unfold a K2DoubleShadow46R5Complement.u at eq
  omega

private theorem monksOdd (p : Nat) : EncuentroAntecedentes.u p % 2 = 1 := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem fresh_iff (j : Nat) : Former (a j) ∧ ¬ Early (a j) ↔ j % 128 ≠ 23 := by
  constructor
  · rintro ⟨old,_⟩ phase
    obtain ⟨_,_,_,_,_,_,no151,_,_,_,_,_,_,_,_⟩ := old
    exact no151 ((row151_iff j).mpr phase)
  · intro phase
    have form : a j = 308+324*(2+4*j) := by unfold a; omega
    obtain ⟨low, eligible⟩ := rankOne65Eligible (2+4*j)
    rw [← form] at low eligible
    refine ⟨⟨low,eligible,?_,?_,?_,?_,?_,?_,?_,?_,?_,notR5 j,?_,?_,?_⟩,notEarly j⟩
    · rintro ⟨s, eq⟩
      unfold a K2Transfer16.u at eq
      omega
    · rintro ⟨h, eq⟩
      rw [K2D12LowResidual.u_value] at eq
      unfold a at eq
      omega
    · rintro ⟨t, _, eq⟩
      rw [K2Early.originalIndex_eq] at eq
      unfold a at eq
      omega
    · rintro ⟨s, eq⟩
      unfold a K2DoubleShadow46R5.u at eq
      omega
    · exact fun hit => phase ((row151_iff j).mp hit)
    · rintro ⟨m, eq⟩
      unfold a D2Row379LowResidual.index at eq
      omega
    · rintro ⟨s, eq⟩
      exact notR5 j ⟨1+128*s,eq⟩
    · rintro ⟨r, eq⟩
      have odd := monksOdd (EncuentroAntecedentes.parameter r)
      unfold CollatzResidualEight.monksIndex a at eq
      omega
    · rintro (⟨e,s,eq⟩ | ⟨r,eq⟩)
      · exact notR5 j ⟨K2DoubleShadow46R5Next.h e s,eq⟩
      · have odd := monksOdd (OtroCilindro.parameter r)
        unfold OtroCilindro.index a at eq
        omega
    · rintro ⟨r, eq⟩
      have odd := monksOdd (MonksResiduoUno.parameter r)
      unfold MonksResiduoUno.index a at eq
      omega
    · rintro ⟨j', eq⟩
      change a j = Base65K2.originalIndex (K2CogenticR26.parameter j') at eq
      exact notEarly j ⟨18+27648*K2CogenticR26.parameter j', eq.trans (K2Early.originalIndex_eq _)⟩
    · rintro ⟨s, eq⟩
      unfold a P2H0Transfer.u at eq
      omega

def Added (i : Nat) : Prop := ∃ j, i=a j
def Remaining65 : Prop := ∀ i, Former i → ¬ Early i → ¬ Added i → Transfer i

theorem remaining_iff (rem : Remaining0) : CollatzResidualK2Early.Remaining65 ↔ Remaining65 := by
  constructor
  · intro old i former noEarly _
    exact old i former noEarly
  · intro next i former noEarly
    by_cases covered : Added i
    · obtain ⟨j,rfl⟩ := covered
      exact transferFamily rem j
    · exact next i former noEarly covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ Remaining65) :=
  CollatzResidualK2Early.convergence_iff_remaining.trans (and_congr_right remaining_iff)

def FreshPhase (s : Nat) : Prop := s % 4 = 2 ∧ s % 512 ≠ 94

theorem freshPhase_iff (s : Nat) :
    FreshPhase s ↔ ∃ j, s=2+4*j ∧ Former (a j) ∧ ¬ Early (a j) := by
  constructor
  · rintro ⟨phase,no151⟩
    refine ⟨s/4,by omega,(fresh_iff _).mpr ?_⟩
    omega
  · rintro ⟨j,rfl,h⟩
    have fresh := (fresh_iff j).mp h
    exact ⟨by omega,by omega⟩

theorem freshPhase_count : ((List.range 512).filter (fun s => s % 4 == 2 && s != 94)).length = 127 := by
  decide +kernel

end CollatzResidualBase65_956
