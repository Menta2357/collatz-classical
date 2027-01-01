import Post1793

namespace No1855
open SixGate (Base guardedSource sep OldPhase)
open GapSkewFast103 CentralBridge Frontier2047HostPartition
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open A11OrderedRestoration (Admitted JointHit)
open A797Prelude (Phase797)
open P53Three (U)
open CollatzResidualBase0Rank0P53Joint73_1107_85 (WasPending NewlyRemoved)
open GapSeven205Compose (masks)
open Phase85Unweighted
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def u (t : Nat) := 23529+5283615080448*t

theorem live_u (t : Nat) : LiveNow (u t) ∧ ¬Base (u t) := by
  unfold u
  apply guardedSource 23529 5283615080448 1001 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 23529+5283615080448*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 23529+5283615080448*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem available_old_u (t : Nat) : LiveNow (u t) ∧ ¬Post1793.Candidate (u t) := by
  have hl := live_u t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨s,es⟩)
  · rcases prior with old | ⟨s,es⟩
    · rcases old with full | ⟨s,es⟩
      · rcases full with base | ⟨s,es⟩
        · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (u t)).mp base with removed | level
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
  · unfold No1793.p u at es
    omega

def v (t : Nat) := 176277+39582418599936*t

theorem live_v (t : Nat) : LiveNow (v t) ∧ ¬Base (v t) := by
  unfold v
  apply guardedSource 176277 39582418599936 149 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 176277+39582418599936*t = index
    rintro ⟨s,rev,h,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 176277+39582418599936*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem available_old_v (t : Nat) : LiveNow (v t) ∧ ¬Post1793.Candidate (v t) := by
  have hl := live_v t
  refine ⟨hl.1, ?_⟩
  rintro (prior | ⟨s,es⟩)
  · rcases prior with old | ⟨s,es⟩
    · rcases old with full | ⟨s,es⟩
      · rcases full with base | ⟨s,es⟩
        · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (v t)).mp base with removed | level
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
  · unfold No1793.p v at es
    omega

private theorem meet_qu (t : Nat) : Converges (X (No1793.q t)) → Converges (X (u t)) := by
  have h := shift_meet (xp ⟨22335,5015306502144⟩) 20 (xp ⟨23529,5283615080448⟩) 28 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_uv (t : Nat) : Converges (Y (u t)) → Converges (X (v t)) := by
  have h := shift_meet (yp ⟨23529,5283615080448⟩) 28 (xp ⟨176277,39582418599936⟩) 42 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_vq (t : Nat) : Converges (Y (v t)) → Converges (Y (No1793.q t)) := by
  have h := shift_meet (yp ⟨176277,39582418599936⟩) 42 (yp ⟨22335,5015306502144⟩) 20 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

theorem route (t : Nat) (pu : Transfer (u t)) (pv : Transfer (v t)) : Transfer (No1793.q t) :=
  fun hx => meet_vq t (pv (meet_uv t (pu (meet_qu t hx))))

def Cut (i : Nat) := ∃ t, i=No1793.q t
def Candidate (i : Nat) := Post1793.Candidate i ∨ Cut i

theorem available_u (t : Nat) : LiveNow (u t) ∧ ¬Candidate (u t) := by
  have hu := available_old_u t
  refine ⟨hu.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · exact hu.2 old
  · unfold u No1793.q at es
    omega

theorem available_v (t : Nat) : LiveNow (v t) ∧ ¬Candidate (v t) := by
  have hv := available_old_v t
  refine ⟨hv.1, ?_⟩
  rintro (old | ⟨s,es⟩)
  · exact hv.2 old
  · unfold v No1793.q at es
    omega

theorem pay (rem : Rest Candidate) (t : Nat) : Transfer (No1793.q t) :=
  route t (rem (u t) (available_u t).1 (available_u t).2)
    (rem (v t) (available_v t).1 (available_v t).2)

theorem remaining_iff : Rest Post1793.Candidate ↔ Rest Candidate := by
  constructor
  · intro rem i live outside
    exact rem i live (fun old => outside (Or.inl old))
  · intro rem i live outside
    by_cases h : Cut i
    · obtain ⟨t,rfl⟩ := h
      exact pay rem t
    · exact rem i live (fun cut => cut.elim outside h)

theorem parent_remaining_iff :
    CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Rest Candidate :=
  Post1793.parent_remaining_iff.trans remaining_iff

theorem fresh_q (t : Nat) : LiveNow (No1793.q t) ∧ ¬Post1793.Candidate (No1793.q t) := by
  have hq := No1793.available_q t
  refine ⟨hq.1, ?_⟩
  rintro (prior | ⟨s,es⟩)
  · rcases prior with old | ⟨s,es⟩
    · exact hq.2 old
    · unfold No1793.q No1873.k at es
      omega
  · unfold No1793.q No1793.p at es
    omega

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Post1793.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old | cut⟩
    · exact (outside old).elim
    · exact cut
  · intro cut
    obtain ⟨t,rfl⟩ := cut
    exact ⟨(fresh_q t).1,(fresh_q t).2,Or.inr ⟨t,rfl⟩⟩

#print axioms pay
#print axioms remaining_iff
#print axioms exact_delta
end No1855
