import CollatzResidualBase0Rank0P53Full2065
import Price2065

namespace No1873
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


def j (t : Nat) := 183+41278242816*t


theorem live_j (t : Nat) : LiveNow (j t) ∧ ¬Base (j t) := by
  unfold j
  apply guardedSource 183 41278242816 183 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 183+41278242816*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 183+41278242816*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega

def k (t : Nat) := 268033+60183678025728*t


theorem live_k (t : Nat) : LiveNow (k t) ∧ ¬Base (k t) := by
  unfold k
  apply guardedSource 268033 60183678025728 1793 t (by omega)
  · unfold sep OldPhase
    refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩ <;> intro p <;> cases p <;> decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rintro (⟨j,k,c,r,_,_⟩ | ⟨j,k,c,r,hc,_⟩)
    · omega
    · rw [Nat.mul_assoc] at hc
      omega
  · generalize eq : 268033+60183678025728*t = index
    rintro ⟨s,rev,k,c,pre,entry,_,ph⟩
    cases pre <;> omega
  · generalize eq : 268033+60183678025728*t = index
    rintro ⟨_,_,s,k,u,bank,_,_,_⟩
    cases bank <;> simp only [A11Favorable.a] at * <;> omega


def Cut (i : Nat) := ∃ t, i=Full2065.c t
def Candidate (i : Nat) := Full2065.Candidate i ∨ Cut i

theorem price_j_a (t : Nat) : NewDown (Full2065.a t) (j t) :=
  AutoRank.sound weights522 ⟨2065,463856467968,183,41278242816⟩ (by decide +kernel) t

theorem price_j_c (t : Nat) : NewDown (Full2065.c t) (j t) :=
  AutoRank.sound weights522 ⟨3921,880602513408,183,41278242816⟩ (by decide +kernel) t

private theorem outside_old (i q : Nat) (phase : i%2048=q) (different17 : q≠17)
    (notBase : ¬Base i) : ¬Full2065.Candidate i := by
  rintro (prior | ⟨t,eq⟩)
  · rcases (CollatzResidualBase0Rank0P53Level41.accumulated i).mp prior with removed | level
    · exact notBase (Or.inl removed)
    · obtain ⟨r,er⟩ := level
      omega
  · unfold Full2065.a at eq
    omega

private theorem outside_cut (i q : Nat) (phase : i%2048=q) (different1873 : q≠1873) : ¬Cut i := by
  rintro ⟨t,eq⟩
  unfold Full2065.c at eq
  omega

theorem available_j (t : Nat) : LiveNow (j t) ∧ ¬Candidate (j t) := by
  have hl := live_j t
  refine ⟨hl.1, ?_⟩
  rintro (old | cut)
  · exact outside_old (j t) 183 (by unfold j; omega) (by decide) hl.2 old
  · exact outside_cut (j t) 183 (by unfold j; omega) (by decide) cut

theorem available_k (t : Nat) : LiveNow (k t) ∧ ¬Candidate (k t) := by
  have hl := live_k t
  refine ⟨hl.1, ?_⟩
  rintro (old | cut)
  · exact outside_old (k t) 1793 (by unfold k; omega) (by decide) hl.2 old
  · exact outside_cut (k t) 1793 (by unfold k; omega) (by decide) cut

private theorem meet_cj (t : Nat) : Converges (X (Full2065.c t)) → Converges (X (j t)) := by
  have h := shift_meet (xp ⟨3921,880602513408⟩) 27 (xp ⟨183,41278242816⟩) 21 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_jk (t : Nat) : Converges (Y (j t)) → Converges (X (k t)) := by
  have h := shift_meet (yp ⟨183,41278242816⟩) 21 (xp ⟨268033,60183678025728⟩) 22 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_kc (t : Nat) : Converges (Y (k t)) → Converges (Y (Full2065.c t)) := by
  have h := shift_meet (yp ⟨268033,60183678025728⟩) 22 (yp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

private theorem route_c (t : Nat) (pj : Transfer (j t)) (pk : Transfer (k t)) : Transfer (Full2065.c t) :=
  fun hx => meet_kc t (pk (meet_jk t (pj (meet_cj t hx))))

theorem selector_c (t : Nat) (ih : Lower Full2065.Candidate (Full2065.c t))
    (pk : Transfer (k t)) : Transfer (Full2065.c t) := by
  have pj := ih (j t) (available_j t).1
    (fun old => (available_j t).2 (Or.inl old)) (price_j_c t)
  exact route_c t pj pk

theorem pay_c (rem : Rest Candidate) (t : Nat) : Transfer (Full2065.c t) :=
  route_c t (rem (j t) (available_j t).1 (available_j t).2)
    (rem (k t) (available_k t).1 (available_k t).2)

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Full2065.Remaining0 ↔ Rest Candidate := by
  constructor
  · intro rem i live outside
    exact rem i live (fun old => outside (Or.inl old))
  · intro rem i live outside
    by_cases h : Cut i
    · obtain ⟨t,rfl⟩ := h
      exact pay_c rem t
    · exact rem i live (fun cut => cut.elim outside h)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Full2065.Candidate i ∧ Candidate i) ↔ Cut i := by
  constructor
  · rintro ⟨_,outside,old | cut⟩
    · exact (outside old).elim
    · exact cut
  · intro cut
    obtain ⟨t,rfl⟩ := cut
    have hl := Full2065.live_c t
    refine ⟨hl.1,?_,Or.inr ⟨t,rfl⟩⟩
    exact outside_old (Full2065.c t) 1873 (by unfold Full2065.c; omega)
      (by decide) hl.2

private theorem meet_ab (t : Nat) : Converges (X (Full2065.a t)) → Converges (X (Full2065.b t)) := by
  have h := shift_meet (xp ⟨2065,463856467968⟩) 34 (xp ⟨261,57982058496⟩) 31 (by decide +kernel) t
  rw [xp_at,xp_at] at h
  exact h

private theorem meet_bc (t : Nat) : Converges (Y (Full2065.b t)) → Converges (X (Full2065.c t)) := by
  have h := shift_meet (yp ⟨261,57982058496⟩) 31 (xp ⟨3921,880602513408⟩) 27 (by decide +kernel) t
  rw [yp_at,xp_at] at h
  exact h

private theorem meet_ca (t : Nat) : Converges (Y (Full2065.c t)) → Converges (Y (Full2065.a t)) := by
  have h := shift_meet (yp ⟨3921,880602513408⟩) 27 (yp ⟨2065,463856467968⟩) 34 (by decide +kernel) t
  rw [yp_at,yp_at] at h
  exact h

theorem selector_a (t : Nat) (ih : Lower Full2065.Candidate (Full2065.a t))
    (pk : Transfer (k t)) : Transfer (Full2065.a t) := by
  have pb := ih (Full2065.b t) (Full2065.available_b t).1
    (Full2065.available_b t).2 (Full2065.price_b t)
  have pj := ih (j t) (available_j t).1
    (fun old => (available_j t).2 (Or.inl old)) (price_j_a t)
  have pc := route_c t pj pk
  exact fun hx => meet_ca t (pc (meet_bc t (pb (meet_ab t hx))))

#print axioms selector_c
#print axioms pay_c
#print axioms remaining_iff
#print axioms exact_delta
#print axioms selector_a
end No1873
