import No1793

namespace Post1793
open RankedUnion
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open P53Balance (Live NewDown weights522)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def u (t : Nat) := 979+220150628352*t

theorem live_u (t : Nat) : LiveNow (u t) ∧ ¬Base (u t) := by
  unfold u
  apply guardedSource 979 220150628352 979 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 979+220150628352*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> try omega
    case r05_19 r =>
      have hr : r = 30+6879707136*t := by omega
      subst r
      cases h with
      | zero =>
          simp at entry ph
          omega
      | succ h =>
          have heven : 2 ∣ 2^(Nat.succ h)*c := by
            refine ⟨2^h*c, ?_⟩
            rw [Nat.pow_succ]
            ac_rfl
          rw [←entry] at heven
          omega
  · generalize eq : 979+220150628352*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_u (t : Nat) : NewDown (No1793.p t) (u t) :=
  AutoRank.sound weights522 ⟨21201,4760622968832,979,220150628352⟩ (by decide +kernel) t

theorem available_u (t : Nat) : LiveNow (u t) ∧ ¬No1793.Candidate (u t) := by
  have hl := live_u t
  refine ⟨hl.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · rcases old with full | ⟨s,es⟩
    · rcases full with prior | ⟨s,es⟩
      · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (u t)).mp prior with removed | level
        · exact hl.2 (Or.inl removed)
        · obtain ⟨r,er⟩ := level
          unfold u at er
          omega
      · unfold Full2065.a u at es
        omega
    · unfold Full2065.c u at es
      omega
  · unfold No1873.k u at es
    omega

def v (t : Nat) := 1957+440301256704*t

theorem live_v (t : Nat) : LiveNow (v t) ∧ ¬Base (v t) := by
  unfold v
  apply guardedSource 1957 440301256704 1957 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 1957+440301256704*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 1957+440301256704*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_v (t : Nat) : NewDown (No1793.p t) (v t) :=
  AutoRank.sound weights522 ⟨21201,4760622968832,1957,440301256704⟩ (by decide +kernel) t

theorem available_v (t : Nat) : LiveNow (v t) ∧ ¬No1793.Candidate (v t) := by
  have hl := live_v t
  refine ⟨hl.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · rcases old with full | ⟨s,es⟩
    · rcases full with prior | ⟨s,es⟩
      · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (v t)).mp prior with removed | level
        · exact hl.2 (Or.inl removed)
        · obtain ⟨r,er⟩ := level
          unfold v at er
          omega
      · unfold Full2065.a v at es
        omega
    · unfold Full2065.c v at es
      omega
  · unfold No1873.k v at es
    omega

def w (t : Nat) := 2481+557256278016*t

theorem live_w (t : Nat) : LiveNow (w t) ∧ ¬Base (w t) := by
  unfold w
  apply guardedSource 2481 557256278016 433 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2481+557256278016*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2481+557256278016*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_w (t : Nat) : NewDown (No1793.p t) (w t) :=
  AutoRank.sound weights522 ⟨21201,4760622968832,2481,557256278016⟩ (by decide +kernel) t

theorem available_w (t : Nat) : LiveNow (w t) ∧ ¬No1793.Candidate (w t) := by
  have hl := live_w t
  refine ⟨hl.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · rcases old with full | ⟨s,es⟩
    · rcases full with prior | ⟨s,es⟩
      · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (w t)).mp prior with removed | level
        · exact hl.2 (Or.inl removed)
        · obtain ⟨r,er⟩ := level
          unfold w at er
          omega
      · unfold Full2065.a w at es
        omega
    · unfold Full2065.c w at es
      omega
  · unfold No1873.k w at es
    omega

private theorem meet_pu (t : Nat) : Converges (X (No1793.p t)) → Converges (X (u t)) := by
  have h := shift_meet (xp ⟨21201,4760622968832⟩) 12 (xp ⟨979,220150628352⟩) 25 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_uv (t : Nat) : Converges (Y (u t)) → Converges (X (v t)) := by
  have h := shift_meet (yp ⟨979,220150628352⟩) 25 (xp ⟨1957,440301256704⟩) 26 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_vw (t : Nat) : Converges (Y (v t)) → Converges (X (w t)) := by
  have h := shift_meet (yp ⟨1957,440301256704⟩) 26 (xp ⟨2481,557256278016⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_wp (t : Nat) : Converges (Y (w t)) → Converges (Y (No1793.p t)) := by
  have h := shift_meet (yp ⟨2481,557256278016⟩) 20 (yp ⟨21201,4760622968832⟩) 12 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route (t : Nat) (pu : Transfer (u t)) (pv : Transfer (v t))
    (pw : Transfer (w t)) : Transfer (No1793.p t) :=
  fun hx => meet_wp t (pw (meet_vw t (pv (meet_uv t (pu (meet_pu t hx))))))

theorem rule (t : Nat) (ih : Lower No1793.Candidate (No1793.p t)) : Transfer (No1793.p t) := by
  have pu := ih (u t) (available_u t).1 (available_u t).2 (price_u t)
  have pv := ih (v t) (available_v t).1 (available_v t).2 (price_v t)
  have pw := ih (w t) (available_w t).1 (available_w t).2 (price_w t)
  exact route t pu pv pw

def Cut (i : Nat) := ∃ t, i=No1793.p t
def Candidate (i : Nat) := No1793.Candidate i ∨ Cut i

theorem solved : Solves No1793.Candidate Cut := by
  rintro i ⟨t,rfl⟩ _ _ ih
  exact rule t ih

theorem remaining_iff : Rest No1793.Candidate ↔ Rest Candidate :=
  RankedUnion.cut solved

theorem parent_remaining_iff :
    CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Rest Candidate :=
  No1793.remaining_iff.trans remaining_iff

theorem fresh_p (t : Nat) : LiveNow (No1793.p t) ∧ ¬No1793.Candidate (No1793.p t) := by
  have hp := No1793.available_p t
  refine ⟨hp.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · exact hp.2 old
  · unfold No1793.p No1873.k at es
    omega

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬No1793.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old | cut⟩
    · exact (outside old).elim
    · exact cut
  · intro cut
    obtain ⟨t,rfl⟩ := cut
    exact ⟨(fresh_p t).1,(fresh_p t).2,Or.inr ⟨t,rfl⟩⟩

#print axioms rule
#print axioms remaining_iff
#print axioms exact_delta
end Post1793
