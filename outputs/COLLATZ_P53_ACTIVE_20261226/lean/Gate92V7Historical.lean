import Gate92V7OnMature

namespace Gate92V7Historical
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
open RebaseJointLast22GuardNo1873 (Delta)
open Gate92V7OnMature (RemainingCandidate)
set_option maxHeartbeats 0

def RetainedPhase (i : Nat) : Prop :=
  i%2048=869 ∨ i%2048=733 ∨ i%2048=2005 ∨ i%2048=1279 ∨
  i%2048=183 ∨ i%2048=979 ∨ i%2048=1957 ∨ i%2048=433

private theorem deltaAvoid (i : Nat) (phase : RetainedPhase i) : ¬Delta i := by
  unfold RetainedPhase at phase
  intro h
  rcases h with (v7|six|nine)|j22
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] at phase <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] at phase <;> omega
  · rcases j22 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at phase
    all_goals omega

private theorem matureAvoid (i : Nat) (old : ¬Joint1001.Candidate i)
    (h167 : i%2048≠167) (h1021 : i%2048≠1021) :
    ¬CollatzResidualBase0Rank0P53K17J22Mature.Cut i := by
  rintro ((k|bridge)|j20|j28)
  · exact ((LTwoK17.oldIff i).mp k).elim old (fun h => h167 (LTwoK17.phaseAll h))
  · exact h1021 (LTwoK17.phaseJ bridge)
  · obtain ⟨w,rfl⟩ := j20
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at h1021
    omega
  · obtain ⟨w,_,rfl⟩ := j28
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at h1021
    omega

private theorem retained (rem : RemainingCandidate) (i : Nat)
    (live : LiveNow i) (old : ¬Joint1001.Candidate i) (phase : RetainedPhase i) : Transfer i := by
  apply rem i live
  rintro (mature|delta)
  · unfold RetainedPhase at phase
    exact matureAvoid i old (by omega) (by omega) mature
  · exact deltaAvoid i phase delta

open No1873 (j k)
open No1793 (p q)
open Post1793 (u v w)

private theorem avoid_delta_c (t : Nat) : ¬Delta (Joint1001.c t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Joint1001.c at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, Joint1001.c] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, Joint1001.c] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [Joint1001.c, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

theorem paid_u (rem : RemainingCandidate) (t : Nat) : Transfer (No1855.u t) :=
  Joint1001.route_u t (retained rem _ (Joint1001.available_a t).1
    (Joint1001.available_a t).2 (by unfold RetainedPhase Joint1001.a; omega))

theorem paid_v (rem : RemainingCandidate) (t : Nat) : Transfer (No1855.v t) := by
  apply Joint1001.route_v t
  · exact retained rem _ (Joint1001.available_b t).1 (Joint1001.available_b t).2
      (by unfold RetainedPhase Joint1001.b; omega)
  · have h := Joint1001.available_c t
    exact rem _ h.1 (fun z => z.elim
      (matureAvoid _ h.2 (by unfold Joint1001.c; omega) (by unfold Joint1001.c; omega))
      (avoid_delta_c t))
  · exact retained rem _ (Joint1001.available_d t).1 (Joint1001.available_d t).2
      (by unfold RetainedPhase Joint1001.d; omega)
  · exact retained rem _ (Joint1001.available_e t).1 (Joint1001.available_e t).2
      (by unfold RetainedPhase Joint1001.e; omega)

theorem paid_q (rem : RemainingCandidate) (t : Nat) : Transfer (q t) :=
  No1855.route t (paid_u rem t) (paid_v rem t)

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


private theorem outside_post (i : Nat)
    (hn : ¬No1793.Candidate i)
    (ph : i%2048=979 ∨ i%2048=1957 ∨ i%2048=433) :
    ¬Joint1001.Candidate i := by
  rintro (((old|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
  · exact hn old
  · unfold p at ph
    omega
  · unfold q at ph
    omega
  · unfold No1855.u at ph
    omega
  · unfold No1855.v at ph
    omega

theorem paid_p (rem : RemainingCandidate) (t : Nat) : Transfer (p t) := by
  apply routeP t
  · exact retained rem _ (Post1793.available_u t).1
      (outside_post _ (Post1793.available_u t).2 (by unfold u; omega))
      (by unfold RetainedPhase u; omega)
  · exact retained rem _ (Post1793.available_v t).1
      (outside_post _ (Post1793.available_v t).2 (by unfold v; omega))
      (by unfold RetainedPhase v; omega)
  · exact retained rem _ (Post1793.available_w t).1
      (outside_post _ (Post1793.available_w t).2 (by unfold w; omega))
      (by unfold RetainedPhase w; omega)

theorem paid_k (rem : RemainingCandidate) (t : Nat) : Transfer (k t) :=
  routeK t (paid_p rem t) (paid_q rem t)

theorem paid_c (rem : RemainingCandidate) (t : Nat) : Transfer (Full2065.c t) := by
  have hj := No1873.available_j t
  have outside : ¬Joint1001.Candidate (j t) := by
    rintro ((((old|⟨s,e⟩)|⟨s,e⟩)|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩)
    · exact hj.2 old
    all_goals simp only [j,k,p,q,No1855.u,No1855.v] at e
    all_goals omega
  exact route_c t (retained rem _ hj.1 outside (by unfold RetainedPhase j; omega)) (paid_k rem t)

end Gate92V7Historical
