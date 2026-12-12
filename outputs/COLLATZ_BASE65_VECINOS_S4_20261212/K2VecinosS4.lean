import CollatzResidualBase65_956

namespace K2VecinosS4

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (Remaining0 outside liftAffine)
open CollatzResidualK2Early (Former Early)
set_option maxRecDepth 8192
set_option maxHeartbeats 60000

def a (m : Nat) := 308+1296*m
def v (m : Nat) := 4386+18432*m
def terminal (m : Nat) := 521+2187*m

theorem entryX (m : Nat) : Path (X (v m)) 7 (X (a m)) 2 88 "EEEOEEO" := by
  have book : Path 13160 7 926 2 88 "EEEOEEO" := by unfold Path; decide +kernel
  rw [show X (v m) = 13160+55296*m by unfold X v; omega,
      show X (a m) = 926+3888*m by unfold X a; omega]
  exact liftAffine (z:=432) book (by decide) (by decide) m

theorem leftY (m : Nat) : Path (Y (a m)) 4 (terminal m) 0 0 "EEEE" := by
  have book : Path 8336 4 521 0 0 "EEEE" := by unfold Path; decide +kernel
  rw [show Y (a m) = 8336+34992*m by unfold Y a; omega,
      show terminal m = 521+2187*m by unfold terminal; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) m

theorem rightY (m : Nat) : Path (Y (v m)) 11 (terminal m) 2 1030 "EOEEEEEEEEO" := by
  have book : Path 118442 11 521 2 1030 "EOEEEEEEEEO" := by unfold Path; decide +kernel
  rw [show Y (v m) = 118442+497664*m by unfold Y v; omega,
      show terminal m = 521+2187*m by unfold terminal; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) m

theorem source (rem : Remaining0) (m : Nat) : Transfer (v m) := by
  apply outside rem
  · exact ⟨2,1097+4608*m,by decide,by omega,by unfold v; omega⟩
  · unfold v
    refine ⟨by omega,by omega,?_⟩
    rintro (⟨j,_,_,eq,_,_⟩ | ⟨j,_,_,eq,_,_⟩) <;> omega
  · unfold v
    omega

theorem transferFamily (rem : Remaining0) (m : Nat) : Transfer (a m) := by
  intro hx
  have hv : Converges (X (v m)) :=
    (converges_shift _ 7).mp (by rwa [(entryX m).1])
  have out := (converges_shift _ 11).mpr (source rem m hv)
  rw [(rightY m).1] at out
  exact (converges_shift _ 4).mp (by rwa [(leftY m).1])

private theorem notEarly (m : Nat) : ¬ Early (a m) := by
  rintro ⟨p, eq⟩
  unfold a at eq
  omega

private theorem notR5 (m : Nat) : ¬ CollatzResidualR5Shadow32.CoveredR5 (a m) := by
  rintro ⟨h, eq⟩
  unfold a K2DoubleShadow46R5Complement.u at eq
  omega

private theorem monksOdd (p : Nat) : EncuentroAntecedentes.u p % 2 = 1 := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem row379_iff (m : Nat) :
    (∃ h, a m = D2Row379LowResidual.index h) ↔ m%2048=77 := by
  constructor
  · rintro ⟨h,eq⟩
    unfold a D2Row379LowResidual.index at eq
    omega
  · intro phase
    refine ⟨m/2048,?_⟩
    unfold a D2Row379LowResidual.index
    omega

theorem fresh_iff (m : Nat) :
    (Former (a m) ∧ ¬ Early (a m) ∧ ¬ CollatzResidualBase65_956.Added (a m))
      ↔ m%2048≠77 := by
  constructor
  · rintro ⟨former,_,_⟩ phase
    obtain ⟨_,_,_,_,_,_,_,no379,_,_,_,_,_,_,_⟩ := former
    exact no379 ((row379_iff m).mpr phase)
  · intro phase
    have form : a m = 308+324*(4*m) := by unfold a; omega
    obtain ⟨low, eligible⟩ := rankOne65Eligible (4*m)
    rw [← form] at low eligible
    refine ⟨⟨low,eligible,?_,?_,?_,?_,?_,?_,?_,?_,?_,notR5 m,?_,?_,?_⟩,notEarly m,?_⟩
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
    · rintro ⟨n,eq⟩
      unfold a D2Row151LowResidual.index at eq
      omega
    · exact fun hit => phase ((row379_iff m).mp hit)
    · rintro ⟨s, eq⟩
      exact notR5 m ⟨1+128*s,eq⟩
    · rintro ⟨r, eq⟩
      have odd := monksOdd (EncuentroAntecedentes.parameter r)
      unfold CollatzResidualEight.monksIndex a at eq
      omega
    · rintro (⟨e,s,eq⟩ | ⟨r,eq⟩)
      · exact notR5 m ⟨K2DoubleShadow46R5Next.h e s,eq⟩
      · have odd := monksOdd (OtroCilindro.parameter r)
        unfold OtroCilindro.index a at eq
        omega
    · rintro ⟨r, eq⟩
      have odd := monksOdd (MonksResiduoUno.parameter r)
      unfold MonksResiduoUno.index a at eq
      omega
    · rintro ⟨j', eq⟩
      change a m = Base65K2.originalIndex (K2CogenticR26.parameter j') at eq
      exact notEarly m ⟨18+27648*K2CogenticR26.parameter j', eq.trans (K2Early.originalIndex_eq _)⟩
    · rintro ⟨s, eq⟩
      unfold a P2H0Transfer.u at eq
      omega

    · rintro ⟨n,eq⟩
      unfold a CollatzResidualBase65_956.a at eq
      omega


def Added (i : Nat) : Prop := ∃ m, i=a m

def Remaining65 : Prop :=
  ∀ i, Former i → ¬ Early i → ¬ CollatzResidualBase65_956.Added i → ¬ Added i → Transfer i

theorem remaining_iff (rem : Remaining0) :
    CollatzResidualBase65_956.Remaining65 ↔ Remaining65 := by
  constructor
  · exact fun prev i old noEarly no956 _ => prev i old noEarly no956
  · intro next i old noEarly no956
    by_cases covered : Added i
    · obtain ⟨m,rfl⟩ := covered
      exact transferFamily rem m
    · exact next i old noEarly no956 covered

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ Remaining65) :=
  CollatzResidualBase65_956.convergence_iff_remaining.trans (and_congr_right remaining_iff)

end K2VecinosS4
