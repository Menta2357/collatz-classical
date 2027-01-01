import CollatzResidualBase65RankOne

namespace Base65ZeroAdmission

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Remaining0 outside)
open CollatzResidualBase65RankOne (LiveBefore Covered)
open CollatzResidualK2Early (Former Early)

def a (j : Nat) := 63+64*j
def u (j : Nat) := 6*a j+4
def v (j : Nat) := 54*a j+42

private theorem factorBelow (k n : Nat) (bound : ¬2^k ∣ n) :
    ∃ r d, r<k ∧ d%2=1 ∧ n=2^r*d := by
  induction k generalizing n with
  | zero =>
    exact False.elim (bound (by simp))
  | succ k ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n,by omega,odd,by simp⟩
    · have half : ¬2^k ∣ n/2 := by
        rintro ⟨d,eq⟩
        apply bound
        refine ⟨d,?_⟩
        calc
          n=2*(n/2) := by omega
          _=2^(k+1)*d := by rw [eq,Nat.pow_succ]; ac_rfl
      obtain ⟨r,d,hr,hd,eq⟩ := ih (n/2) half
      refine ⟨r+1,d,by omega,hd,?_⟩
      calc
        n=2*(n/2) := by omega
        _=2^(r+1)*d := by rw [eq,Nat.pow_succ]; ac_rfl

theorem u_admission (j : Nat) (guard : ¬4096 ∣ a j+1) :
    LowRank (u j) ∧ Eligible0 (u j) ∧ u j%32=30 := by
  have bound : ¬2^6 ∣ j+1 := by
    rintro ⟨d,eq⟩
    apply guard
    refine ⟨d,?_⟩
    unfold a
    simp only [Nat.reducePow] at eq
    omega
  obtain ⟨r,d,hr,odd,eq⟩ := factorBelow 6 (j+1) bound
  refine ⟨⟨r+7,3*d,by omega,by omega,?_⟩, ?_, by unfold u a; omega⟩
  · have shape : u j+2=384*(j+1) := by unfold u a; omega
    rw [shape,eq,Nat.pow_add,show (2:Nat)^7=128 by decide,
        show 384=128*3 by decide]
    ac_rfl
  · unfold u a
    refine ⟨by omega,by omega,?_⟩
    rintro (⟨b,_,_,e,_,_⟩ | ⟨b,_,_,e,_,_⟩) <;> omega

theorem v_admission (j : Nat) : LowRank (v j) ∧ Eligible0 (v j) ∧ v j%32=20 := by
  refine ⟨⟨1,1723+1728*j,by decide,by omega,by unfold v a; omega⟩,
    ?_,by unfold v a; omega⟩
  unfold v a
  refine ⟨by omega,by omega,?_⟩
  rintro (⟨b,k,d,e,eq,phase⟩ | ⟨b,_,_,e,_,_⟩)
  · have hb : b=861+864*j := by omega
    have hc : (9*b+1)%32=6 := by rw [hb]; omega
    cases k with
    | zero =>
      simp at eq phase
      omega
    | succ k =>
      have shape : 2*4^(k+1)*d=8*(4^k*d) := by
        rw [Nat.pow_succ, show (8 : Nat) = 2*4 by decide]
        ac_rfl
      rw [shape] at eq
      omega
  · omega

theorem sources (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat)
    (guard : ¬4096 ∣ ((63+64*j)+1)) :
    Transfer (6*(63+64*j)+4) ∧ Transfer (54*(63+64*j)+42) := by
  obtain ⟨ul,ue,up⟩ := u_admission j guard
  obtain ⟨vl,ve,vp⟩ := v_admission j
  exact ⟨outside rem ul ue (by omega),outside rem vl ve (by omega)⟩

def Guard (i : Nat) : Prop := i%64=63

theorem guard_iff (i : Nat) (eligible : Eligible65 i) :
    Guard i ↔ i%5184=2495 ∧ ¬4096 ∣ i+1 := by
  obtain ⟨phase,reserve,_⟩ := eligible
  unfold Guard
  constructor
  · intro h
    exact ⟨by omega,reserve⟩
  · rintro ⟨h,_⟩
    omega

def OddClear (i : Nat) : Prop :=
  (¬ ∃ r, i=CollatzResidualEight.monksIndex r) ∧
  ¬ OtroCilindro.Covered i ∧ ¬ MonksResiduoUno.Covered i ∧ ¬ CollatzResidualP2H0.CoveredP2 i

theorem existed_iff (i : Nat) (guard : Guard i) :
    (LiveBefore i ∧ ¬Covered i) ↔ Eligible65 i ∧ OddClear i := by
  constructor
  · rintro ⟨⟨former,_,_,_⟩,_⟩
    obtain ⟨_,eligible,_,_,_,_,_,_,_,no95,noNew,_,no89,_,noP2⟩ := former
    exact ⟨eligible,no95,(fun h => noNew (Or.inr h)),no89,noP2⟩
  · rintro ⟨eligible,no95,no43,no89,noP2⟩
    have odd : i%2=1 := by unfold Guard at guard; omega
    have low : LowRank i := ⟨0,i+2,by decide,by omega,by simp⟩
    refine ⟨⟨⟨low,eligible,?_,?_,?_,?_,?_,?_,?_,no95,?_,?_,no89,?_,noP2⟩,?_,?_,?_⟩,?_⟩
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold K2Transfer16.u at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq,K2D12LowResidual.u_value] at odd
      omega
    · intro matchLong
      obtain ⟨j,eq⟩ := (K2LongParameter.family_iff_parameter i).mpr matchLong
      rw [eq] at odd
      unfold K2LongLowResidual.U at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold K2DoubleShadow46R5.u at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold D2Row151LowResidual.index at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold D2Row379LowResidual.index at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold K2DoubleShadow46R5Complement.selected K2DoubleShadow46R5Complement.u at odd
      omega
    · rintro (⟨e,j,eq⟩ | other)
      · rw [eq] at odd
        unfold CollatzResidualEleven.k2Index K2DoubleShadow46R5Complement.u at odd
        omega
      · exact no43 other
    · rintro ⟨h,eq⟩
      rw [eq] at odd
      unfold K2DoubleShadow46R5Complement.u at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq,K2CogenticR26.index_value] at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold CollatzResidualBase65_956.a at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold K2VecinosS4.a at odd
      omega
    · rintro ⟨j,eq⟩
      rw [eq] at odd
      unfold CollatzResidualBase65RankOne.index at odd
      omega

private theorem original_injective {t u : Nat}
    (eq : DescensoPosterior.originalIndex t=DescensoPosterior.originalIndex u) : t=u := by
  unfold DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed at eq
  omega

theorem original_odd_clear (t : Nat) (phase : t%128≠0) :
    OddClear (DescensoPosterior.originalIndex t) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨r,eq⟩
    have p : t=32768*EncuentroAntecedentes.parameter r := original_injective eq
    omega
  · rintro ⟨r,eq⟩
    have p : t=32768*OtroCilindro.parameter r := original_injective eq
    omega
  · rintro ⟨r,eq⟩
    have p : t=32768*MonksResiduoUno.parameter r := original_injective eq
    omega
  · rintro ⟨r,eq⟩
    rw [P2H0Transfer.historical] at eq
    have p := original_injective eq
    unfold P2H0Transfer.t at p
    simp only [Nat.reducePow] at p
    omega

private theorem outside_h0 {n : Nat} (phase : n%64=23) : ¬ Base65H0.Guard n := by
  intro h
  cases h <;> omega

def witness (r : Nat) := DescensoPosterior.originalIndex (64+128*r)

theorem witness_fresh (r : Nat) : Guard (witness r) ∧ LiveBefore (witness r) ∧ ¬Covered (witness r) := by
  have g : Guard (witness r) := by
    unfold Guard witness DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
    omega
  have eligible : Eligible65 (witness r) := by
    unfold witness
    apply (DescensoPosterior.original_eligible65_iff _).mpr
    apply outside_h0
    unfold Base65H0.L
    omega
  exact ⟨g,(existed_iff _ g).mpr ⟨eligible,original_odd_clear _ (by omega)⟩⟩

theorem witness_injective {r s : Nat} (eq : witness r=witness s) : r=s := by
  have p := original_injective eq
  omega

end Base65ZeroAdmission
