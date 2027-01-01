import CollatzResidualBase0Rank0P53No1873

namespace No1793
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


def p (t : Nat) := 21201+4760622968832*t


theorem live_p (t : Nat) : LiveNow (p t) ∧ ¬Base (p t) := by
  unfold p
  apply guardedSource 21201 4760622968832 721 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 21201+4760622968832*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 21201+4760622968832*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_p (t : Nat) : NewDown (No1873.k t) (p t) :=
  AutoRank.sound weights522 ⟨268033,60183678025728,21201,4760622968832⟩ (by decide +kernel) t

theorem available_p (t : Nat) : LiveNow (p t) ∧ ¬No1873.Candidate (p t) := by
  have hl := live_p t
  refine ⟨hl.1, ?_⟩
  rintro (full | ⟨r,eq⟩)
  · rcases full with prior | ⟨r,eq⟩
    · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (p t)).mp prior with removed | level
      · exact hl.2 (Or.inl removed)
      · obtain ⟨s,es⟩ := level
        unfold p at es
        omega
    · unfold Full2065.a p at eq
      omega
  · unfold Full2065.c p at eq
    omega

def q (t : Nat) := 22335+5015306502144*t


theorem live_q (t : Nat) : LiveNow (q t) ∧ ¬Base (q t) := by
  unfold q
  apply guardedSource 22335 5015306502144 1855 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 22335+5015306502144*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 22335+5015306502144*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_q (t : Nat) : NewDown (No1873.k t) (q t) :=
  AutoRank.sound weights522 ⟨268033,60183678025728,22335,5015306502144⟩ (by decide +kernel) t

theorem available_q (t : Nat) : LiveNow (q t) ∧ ¬No1873.Candidate (q t) := by
  have hl := live_q t
  refine ⟨hl.1, ?_⟩
  rintro (full | ⟨r,eq⟩)
  · rcases full with prior | ⟨r,eq⟩
    · rcases (CollatzResidualBase0Rank0P53Level41.accumulated (q t)).mp prior with removed | level
      · exact hl.2 (Or.inl removed)
      · obtain ⟨s,es⟩ := level
        unfold q at es
        omega
    · unfold Full2065.a q at eq
      omega
  · unfold Full2065.c q at eq
    omega


private theorem meet_kp (t : Nat) : Converges (X (No1873.k t)) → Converges (X (p t)) := by
  have h := shift_meet (xp ⟨268033,60183678025728⟩) 22
    (xp ⟨21201,4760622968832⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_pq (t : Nat) : Converges (Y (p t)) → Converges (X (q t)) := by
  have h := shift_meet (yp ⟨21201,4760622968832⟩) 12
    (xp ⟨22335,5015306502144⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_qk (t : Nat) : Converges (Y (q t)) → Converges (Y (No1873.k t)) := by
  have h := shift_meet (yp ⟨22335,5015306502144⟩) 20
    (yp ⟨268033,60183678025728⟩) 22 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route (t : Nat) (pp : Transfer (p t)) (pq : Transfer (q t)) : Transfer (No1873.k t) :=
  fun hx => meet_qk t (pq (meet_pq t (pp (meet_kp t hx))))

theorem rule (t : Nat) (ih : Lower No1873.Candidate (No1873.k t)) : Transfer (No1873.k t) := by
  have pp := ih (p t) (available_p t).1 (available_p t).2 (price_p t)
  have pq := ih (q t) (available_q t).1 (available_q t).2 (price_q t)
  exact route t pp pq

def Cut (i : Nat) := ∃ t, i=No1873.k t
def Candidate (i : Nat) := No1873.Candidate i ∨ Cut i

theorem solved : Solves No1873.Candidate Cut := by
  rintro i ⟨t,rfl⟩ _ _ ih
  exact rule t ih

theorem remaining_iff :
    CollatzResidualBase0Rank0P53No1873.Remaining0 ↔ Rest Candidate :=
  RankedUnion.cut solved

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬No1873.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old | cut⟩
    · exact (outside old).elim
    · exact cut
  · intro cut
    obtain ⟨t,rfl⟩ := cut
    exact ⟨(No1873.available_k t).1,(No1873.available_k t).2,Or.inr ⟨t,rfl⟩⟩

#print axioms rule
#print axioms solved
#print axioms remaining_iff
#print axioms exact_delta
end No1793
