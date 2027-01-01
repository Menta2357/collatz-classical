import K2Early

/-! Early K2 transfer under the W768 exterior.  The old Base65 guard is
    retained verbatim as a conjunction, including redundant exclusions.
    Only its intersection with the new family counts as a fresh removal. -/
namespace CollatzResidualK2Early

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Remaining0)
set_option maxHeartbeats 1300000

def Former (i : Nat) : Prop :=
  LowRank i ∧ Eligible65 i ∧
  (¬ ∃ s, i = K2Transfer16.u s) ∧
  (¬ ∃ h, i = K2D12LowResidual.u h) ∧
  (¬ ∃ t, t % 4096 = 3293 ∧ i = Base65K2.originalIndex t) ∧
  (¬ ∃ s, i = K2DoubleShadow46R5.u s) ∧
  (¬ ∃ m, i = D2Row151LowResidual.index m) ∧
  (¬ ∃ m, i = D2Row379LowResidual.index m) ∧
  (¬ ∃ s, i = K2DoubleShadow46R5Complement.selected s) ∧
  (¬ ∃ r, i = CollatzResidualEight.monksIndex r) ∧
  ¬ CollatzResidualEleven.Covered65 i ∧ ¬ CollatzResidualR5Shadow32.CoveredR5 i ∧
  ¬ MonksResiduoUno.Covered i ∧ ¬ K2CogenticR26.Covered i ∧ ¬ CollatzResidualP2H0.CoveredP2 i

theorem former_iff : CollatzResidualP2H0.Remaining65 ↔ ∀ i, Former i → Transfer i := by
  constructor
  · intro h i hi
    obtain ⟨a,b,c,d,e,f,g,j,k,l,m,n,o,p,q⟩ := hi
    exact h i a b c d e f g j k l m n o p q
  · intro h i a b c d e f g j k l m n o p q
    exact h i ⟨a,b,c,d,e,f,g,j,k,l,m,n,o,p,q⟩

def Early (i : Nat) : Prop := ∃ p, i = 632+20736*p
def Fresh (i : Nat) : Prop := Former i ∧ Early i
def Remaining65 : Prop := ∀ i, Former i → ¬ Early i → Transfer i

theorem early_transfer (rem : Remaining0) {i : Nat} (h : Early i) : Transfer i := by
  obtain ⟨p,rfl⟩ := h
  exact K2Early.transferFamily rem p

theorem remaining_iff (rem : Remaining0) :
    CollatzResidualP2H0.Remaining65 ↔ Remaining65 := by
  rw [former_iff]
  constructor
  · exact fun h i old _ => h i old
  · intro h i old
    by_cases inFamily : Early i
    · exact early_transfer rem inFamily
    · exact h i old inFamily

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ (Remaining0 ∧ Remaining65) :=
  CollatzResidualBase0W768Complete.convergence_iff_remaining.trans
    (and_congr_right remaining_iff)

-- The exact overlaps on the literal K2 parameter. D12, both shadow
-- selectors and the K2 arm of Covered65 are already in the r=5 lane.
def Duplicate (t : Nat) : Prop :=
  t%65536=16 ∨ t%4096=1245 ∨ t%4096=3293 ∨
    ∃ j, t=K2CogenticR26.parameter j

private theorem early_admitted (p : Nat) :
    LowRank (632+20736*p) ∧ Eligible65 (632+20736*p) := by
  constructor
  · exact ⟨1,317+10368*p,by decide,by omega,by omega⟩
  · refine ⟨by omega,by omega,?_⟩
    rintro (⟨t,h⟩ | ⟨j,a,k,c,h,_⟩ | ⟨t,h,_⟩)
    · unfold Base65Odd.seed at h
      omega
    · unfold Base65Nexo.seed at h
      omega
    · unfold Base65H0.seed Base65Nexo.seed at h
      omega

private theorem monks_odd (p : Nat) : EncuentroAntecedentes.u p % 2 = 1 := by
  unfold EncuentroAntecedentes.u DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

private theorem original_eq (t : Nat) :
    Base65K2.originalIndex t = 373880+573308928*t := by
  rw [K2Early.originalIndex_eq]
  omega

private theorem duplicate_excluded (t : Nat) (hd : Duplicate t) :
    ¬ Former (Base65K2.originalIndex t) := by
  rintro ⟨_,_,no16,_,noLong,_,_,_,_,_,_,noR5,_,no26,_⟩
  rcases hd with h|h|h|⟨j,rfl⟩
  · apply no16
    refine ⟨t/65536,?_⟩
    rw [original_eq]
    unfold K2Transfer16.u
    omega
  · apply noR5
    refine ⟨t/4096,?_⟩
    rw [original_eq]
    unfold K2DoubleShadow46R5Complement.u
    omega
  · exact noLong ⟨t,h,rfl⟩
  · exact no26 ⟨j,rfl⟩

theorem fresh_exact (p : Nat) :
    Fresh (632+20736*p) ↔ ¬ ∃ t, p=18+27648*t ∧ Duplicate t := by
  constructor
  · rintro ⟨old,_⟩ ⟨t,rfl,hd⟩
    rw [← K2Early.originalIndex_eq] at old
    exact duplicate_excluded t hd old
  intro clear
  have avoid : ∀ t, Duplicate t → 632+20736*p ≠ Base65K2.originalIndex t := by
    intro t ht eq
    rw [K2Early.originalIndex_eq] at eq
    exact clear ⟨t,by omega,ht⟩
  have noR5 : ¬ CollatzResidualR5Shadow32.CoveredR5 (632+20736*p) := by
    rintro ⟨h,hh⟩
    apply avoid (1245+4096*h) (Or.inr (Or.inl (by omega)))
    rw [original_eq,hh]
    unfold K2DoubleShadow46R5Complement.u
    omega
  obtain ⟨low,ok⟩ := early_admitted p
  refine ⟨⟨low,ok,?_,?_,?_,?_,?_,?_,?_,?_,?_,noR5,?_,?_,?_⟩,⟨p,rfl⟩⟩
  · rintro ⟨s,h⟩
    apply avoid (16+65536*s) (Or.inl (by omega))
    rw [original_eq,h]
    unfold K2Transfer16.u
    omega
  · rintro ⟨s,h⟩
    apply noR5
    refine ⟨8*s,?_⟩
    rw [h,K2D12LowResidual.u_value]
    unfold K2DoubleShadow46R5Complement.u
    omega
  · rintro ⟨t,h,eq⟩
    exact avoid t (Or.inr (Or.inr (Or.inl h))) eq
  · rintro ⟨s,h⟩
    apply noR5
    refine ⟨35+128*s,?_⟩
    rw [h]
    unfold K2DoubleShadow46R5.u K2DoubleShadow46R5Complement.u
    omega
  · rintro ⟨m,eq⟩
    unfold D2Row151LowResidual.index at eq
    omega
  · rintro ⟨m,eq⟩
    unfold D2Row379LowResidual.index at eq
    omega
  · rintro ⟨s,eq⟩
    exact noR5 ⟨1+128*s,eq⟩
  · rintro ⟨r,eq⟩
    have odd := monks_odd (EncuentroAntecedentes.parameter r)
    unfold CollatzResidualEight.monksIndex at eq
    omega
  · rintro (⟨e,s,eq⟩ | ⟨r,eq⟩)
    · exact noR5 ⟨K2DoubleShadow46R5Next.h e s,eq⟩
    · have odd := monks_odd (OtroCilindro.parameter r)
      unfold OtroCilindro.index at eq
      omega
  · rintro ⟨r,eq⟩
    have odd := monks_odd (MonksResiduoUno.parameter r)
    unfold MonksResiduoUno.index at eq
    omega
  · rintro ⟨j,eq⟩
    exact avoid _ (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩))) eq
  · rintro ⟨s,eq⟩
    unfold P2H0Transfer.u at eq
    omega

theorem fresh_original (t : Nat) :
    Fresh (Base65K2.originalIndex t) ↔ ¬ Duplicate t := by
  rw [K2Early.originalIndex_eq, fresh_exact]
  constructor
  · exact fun h hd => h ⟨t,rfl,hd⟩
  · rintro h ⟨u,heq,hd⟩
    have tu : t=u := by omega
    exact h (tu.symm ▸ hd)

theorem fresh_R25 (z : Nat) :
    Fresh (Base65K2.originalIndex (7437170461+2^34*(8+2^23*z))) := by
  rw [fresh_original]
  rintro (h | h | h | ⟨j,h⟩)
  · omega
  · omega
  · omega
  · unfold K2CogenticR26.parameter at h
    omega

end CollatzResidualK2Early
