import CollatzResidualBase0Rank0P53Level41

namespace Full2065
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

def a (t : Nat) := 2065+463856467968*t
def b (t : Nat) := 261+57982058496*t
def c (t : Nat) := 3921+880602513408*t
def Full (i : Nat) := ∃ t, i=a t
def Candidate (i : Nat) := Level41.Candidate i ∨ Full i

theorem live_a (t : Nat) : LiveNow (a t) ∧ ¬Base (a t) := by
  unfold a
  apply guardedSource 2065 463856467968 17 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 2065+463856467968*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 2065+463856467968*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem live_b (t : Nat) : LiveNow (b t) ∧ ¬Base (b t) := by
  unfold b
  apply guardedSource 261 57982058496 261 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 261+57982058496*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 261+57982058496*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem live_c (t : Nat) : LiveNow (c t) ∧ ¬Base (c t) := by
  unfold c
  apply guardedSource 3921 880602513408 1873 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 3921+880602513408*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 3921+880602513408*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

theorem price_b (t : Nat) : NewDown (a t) (b t) :=
  AutoRank.sound weights522 ⟨2065,463856467968,261,57982058496⟩ (by decide +kernel) t

private theorem outside_old (i q : Nat) (phase : i%2048=q) (different : q≠17)
    (notBase : ¬Base i) : ¬Level41.Candidate i := by
  intro old
  rcases (CollatzResidualBase0Rank0P53Level41.accumulated i).mp old with removed | level
  · exact notBase (Or.inl removed)
  · obtain ⟨k,eq⟩ := level
    omega

private theorem outside_full (i q : Nat) (phase : i%2048=q) (different : q≠17) : ¬Full i := by
  rintro ⟨t,eq⟩
  unfold a at eq
  omega

theorem available_b (t : Nat) : LiveNow (b t) ∧ ¬Candidate (b t) := by
  have hl := live_b t
  refine ⟨hl.1, ?_⟩
  rintro (old | full)
  · exact outside_old (b t) 261 (by unfold b; omega) (by decide) hl.2 old
  · exact outside_full (b t) 261 (by unfold b; omega) (by decide) full

theorem available_c (t : Nat) : LiveNow (c t) ∧ ¬Candidate (c t) := by
  have hl := live_c t
  refine ⟨hl.1, ?_⟩
  rintro (old | full)
  · exact outside_old (c t) 1873 (by unfold c; omega) (by decide) hl.2 old
  · exact outside_full (c t) 1873 (by unfold c; omega) (by decide) full

private theorem meet_ab (t : Nat) : Converges (X (a t)) → Converges (X (b t)) := by
  have h := shift_meet (xp ⟨2065,463856467968⟩) 34 (xp ⟨261,57982058496⟩) 31 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_bc (t : Nat) : Converges (Y (b t)) → Converges (X (c t)) := by
  have h := shift_meet (yp ⟨261,57982058496⟩) 31 (xp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_ca (t : Nat) : Converges (Y (c t)) → Converges (Y (a t)) := by
  have h := shift_meet (yp ⟨3921,880602513408⟩) 27 (yp ⟨2065,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route (t : Nat) (pb : Transfer (b t)) (pc : Transfer (c t)) : Transfer (a t) :=
  fun hx => meet_ca t (pc (meet_bc t (pb (meet_ab t hx))))

theorem selector (t : Nat) (ih : Lower Level41.Candidate (a t))
    (pc : Transfer (c t)) : Transfer (a t) := by
  have pb := ih (b t) (available_b t).1
    (fun old => (available_b t).2 (Or.inl old)) (price_b t)
  exact route t pb pc

theorem pay (rem : Rest Candidate) (t : Nat) : Transfer (a t) :=
  route t (rem (b t) (available_b t).1 (available_b t).2)
    (rem (c t) (available_c t).1 (available_c t).2)

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Level41.Remaining0 ↔ Rest Candidate := by
  constructor
  · intro rem i live outside
    exact rem i live (fun old => outside (Or.inl old))
  · intro rem i live outside
    by_cases h : Full i
    · obtain ⟨t,rfl⟩ := h
      exact pay rem t
    · exact rem i live (fun cut => cut.elim outside h)

private theorem phase_old_iff (t : Nat) : Level41.Level41 (a t) ↔ t%2^41=0 := by
  unfold Level41.Level41 a
  constructor
  · rintro ⟨k,eq⟩
    omega
  · intro h
    exact ⟨t/(2^41), by omega⟩

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Level41.Candidate i ∧ Candidate i) ↔
      (∃ t, i=a t ∧ t%2^41≠0) := by
  constructor
  · rintro ⟨_,outside,old | ⟨t,eq⟩⟩
    · exact (outside old).elim
    · refine ⟨t,eq,?_⟩
      intro hz
      apply outside
      exact (CollatzResidualBase0Rank0P53Level41.accumulated i).mpr
        (Or.inr (by rw [eq]; exact (phase_old_iff t).mpr hz))
  · rintro ⟨t,rfl,hz⟩
    have hl := live_a t
    refine ⟨hl.1,?_,Or.inr ⟨t,rfl⟩⟩
    intro old
    rcases (CollatzResidualBase0Rank0P53Level41.accumulated (a t)).mp old with removed | level
    · exact hl.2 (Or.inl removed)
    · exact hz ((phase_old_iff t).mp level)

#print axioms selector
#print axioms pay
#print axioms remaining_iff
#print axioms exact_delta
end Full2065
