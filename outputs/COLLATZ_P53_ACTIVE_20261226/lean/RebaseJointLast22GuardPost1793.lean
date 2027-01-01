import RebaseJointLast22GuardNo1873
import Post1793
namespace RebaseJointLast22GuardPost1793
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open No1793 (p q)
open Post1793 (u v w)
set_option maxHeartbeats 6000000
def Cut (i : Nat) := RebaseJointLast22GuardNo1873.Cut i ∨ No1793.Cut i ∨ Post1793.Cut i

private theorem phaseAvoid (i : Nat) (h : i%2048=979 ∨ i%2048=1957 ∨ i%2048=433 ∨ i%2048=1855)
    (out : ¬Full2065.Candidate i) : ¬ RebaseJointLast22GuardNo1873.Cut i := by
  rintro (((prior|((old|v7)|six|nine))|j2)|⟨t,rfl⟩)
  · exact out prior
  · exact out (.inl ((CollatzResidualBase0Rank0P53Level41.accumulated i).mpr (.inl old)))
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] at h <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] at h <;> omega
  · rcases j2 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    · unfold JointGate92V7Bridge6_22.target at h
      omega
    · unfold JointGate92V7Bridge6_22.target3 at h
      omega
    · unfold JointGate92V7Bridge6_22.target6 at h
      omega
    · unfold JointGate92V7Bridge6_22.target54 at h
      omega
    · unfold JointGate92V7Bridge6_22.target86 at h
      omega
    · unfold JointGate92V7Bridge6_22.target118 at h
      omega
    · unfold JointGate92V7Last22Guard.edge22 at h
      omega
  · unfold Full2065.c at h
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

private theorem routeK (t : Nat) (pp : Transfer (p t)) (pq : Transfer (q t)) : Transfer (No1873.k t) :=
  fun hx => meet_qk t (pq (meet_pq t (pp (meet_kp t hx))))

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

private theorem routeP (t : Nat) (pu : Transfer (u t)) (pv : Transfer (v t))
    (pw : Transfer (w t)) : Transfer (No1793.p t) :=
  fun hx => meet_wp t (pw (meet_vw t (pv (meet_uv t (pu (meet_pu t hx))))))


private theorem keep (i : Nat) (hl : LiveNow i) (hOld : ¬ No1793.Candidate i)
    (hp : i%2048=979 ∨ i%2048=1957 ∨ i%2048=433 ∨ i%2048=1855)
    (rest : Rest Cut) : Transfer i := by
  apply rest i hl
  rintro (hr|hk|⟨s,hs⟩)
  · exact phaseAvoid i hp (fun x => hOld (.inl (.inl x))) hr
  · exact hOld (.inr hk)
  · have hm := congrArg (fun x : Nat => x%2048) hs
    change i%2048 = No1793.p s%2048 at hm
    unfold No1793.p at hm
    omega

private theorem restoreP (t : Nat) (rest : Rest Cut) : Transfer (p t) :=
  routeP t
    (keep _ (Post1793.available_u t).1 (Post1793.available_u t).2 (by left; unfold u; omega) rest)
    (keep _ (Post1793.available_v t).1 (Post1793.available_v t).2 (by right; left; unfold v; omega) rest)
    (keep _ (Post1793.available_w t).1 (Post1793.available_w t).2 (by right; right; left; unfold w; omega) rest)

theorem restore_joint : Rest RebaseJointLast22GuardNo1873.Cut ↔ Rest Cut := by
  constructor
  · intro hn i hi hout
    exact hn i hi (fun z => hout (.inl z))
  · intro rest i hi hout
    by_cases hk : No1793.Cut i
    · obtain ⟨t,rfl⟩ := hk
      have hq := No1793.available_q t
      have noK : ¬No1793.Cut (q t) := by
        rintro ⟨r,eq⟩
        unfold q No1873.k at eq
        omega
      exact routeK t (restoreP t rest)
        (keep _ hq.1 (fun z => z.elim hq.2 noK) (by right; right; right; unfold q; omega) rest)
    · by_cases hp : Post1793.Cut i
      · obtain ⟨t,rfl⟩ := hp
        exact restoreP t rest
      · exact rest i hi (fun z => z.elim hout (fun q' => q'.elim hk hp))

theorem remaining_iff : Rest Post1793.Candidate ↔ Rest Cut :=
  Post1793.parent_remaining_iff.symm.trans
    (RebaseJointLast22GuardNo1873.remaining_iff.trans restore_joint)
end RebaseJointLast22GuardPost1793
