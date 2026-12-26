import Joint1001
import JointLast22No1855Exact

namespace JointGate2065
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open RebaseJointLast22GuardNo1873 (Delta)
set_option maxHeartbeats 15000000
set_option maxRecDepth 16384

def Candidate (i : Nat) : Prop := Joint1001.Candidate i ∨ Delta i

private theorem avoid_delta_a (t : Nat) : ¬Delta (Joint1001.a t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Joint1001.a at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, Joint1001.a] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, Joint1001.a] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [Joint1001.a, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

private theorem avoid_delta_b (t : Nat) : ¬Delta (Joint1001.b t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Joint1001.b at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, Joint1001.b] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, Joint1001.b] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [Joint1001.b, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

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

private theorem avoid_delta_d (t : Nat) : ¬Delta (Joint1001.d t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Joint1001.d at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, Joint1001.d] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, Joint1001.d] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [Joint1001.d, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

private theorem avoid_delta_e (t : Nat) : ¬Delta (Joint1001.e t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold Joint1001.e at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, Joint1001.e] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, Joint1001.e] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [Joint1001.e, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

private theorem avoid_delta_u (t : Nat) : ¬Delta (No1855.u t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold No1855.u at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, No1855.u] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, No1855.u] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [No1855.u, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

private theorem avoid_delta_v (t : Nat) : ¬Delta (No1855.v t) := by
  intro h
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold No1855.v at H
    omega
  · obtain ⟨p,r,eq⟩ := six
    cases p <;> simp only [SixGate.origin, No1855.v] at eq <;> omega
  · obtain ⟨p,r,eq⟩ := nine
    cases p <;> simp only [RankGate.origin, No1855.v] at eq <;> omega
  · rcases j2 with ((⟨r,_,eq⟩|⟨r,eq⟩)|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩|⟨r,eq⟩)|⟨r,_,eq⟩
    all_goals simp only [No1855.v, JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3, JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54, JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118, JointGate92V7Last22Guard.edge22] at eq
    all_goals omega

private theorem pay_a (rem : Rest Candidate) (t : Nat) : Transfer (Joint1001.a t) := by
  have h := Joint1001.available_a t
  apply rem (Joint1001.a t) h.1
  intro cut
  exact cut.elim h.2 (avoid_delta_a t)

private theorem pay_b (rem : Rest Candidate) (t : Nat) : Transfer (Joint1001.b t) := by
  have h := Joint1001.available_b t
  apply rem (Joint1001.b t) h.1
  intro cut
  exact cut.elim h.2 (avoid_delta_b t)

private theorem pay_c (rem : Rest Candidate) (t : Nat) : Transfer (Joint1001.c t) := by
  have h := Joint1001.available_c t
  apply rem (Joint1001.c t) h.1
  intro cut
  exact cut.elim h.2 (avoid_delta_c t)

private theorem pay_d (rem : Rest Candidate) (t : Nat) : Transfer (Joint1001.d t) := by
  have h := Joint1001.available_d t
  apply rem (Joint1001.d t) h.1
  intro cut
  exact cut.elim h.2 (avoid_delta_d t)

private theorem pay_e (rem : Rest Candidate) (t : Nat) : Transfer (Joint1001.e t) := by
  have h := Joint1001.available_e t
  apply rem (Joint1001.e t) h.1
  intro cut
  exact cut.elim h.2 (avoid_delta_e t)

private theorem old_in_legacy (i : Nat) (h : No1855.Candidate i) :
    JointLast22No1855Exact.Cut i := by
  rcases h with ((((prior|hc)|hk)|hp)|hq)
  · exact .inl (.inl (.inl (.inl (.inl prior))))
  · exact .inl (.inl (.inr hc))
  · exact .inl (.inr (.inl hk))
  · exact .inl (.inr (.inr hp))
  · exact .inr hq

private theorem restore_old (rem : Rest Candidate) : Rest No1855.Candidate := by
  have rem_aux : Rest (fun i => No1855.Candidate i ∨ Delta i) := by
    intro i hi hout
    by_cases hcut : Joint1001.Cut i
    · rcases hcut with ⟨t,rfl⟩ | ⟨t,rfl⟩
      · exact Joint1001.route_u t (pay_a rem t)
      · exact Joint1001.route_v t (pay_b rem t) (pay_c rem t)
          (pay_d rem t) (pay_e rem t)
    · apply rem i hi
      rintro ((old|cut)|delta)
      · exact hout (.inl old)
      · exact hcut cut
      · exact hout (.inr delta)
  have rem_legacy : Rest JointLast22No1855Exact.Cut := by
    intro i hi hout
    apply rem_aux i hi
    intro cut
    rcases cut with old | delta
    · exact hout (old_in_legacy i old)
    · exact hout ((JointLast22No1855Exact.exact_delta i).mpr delta).2.2
  exact JointLast22No1855Exact.remaining_iff.mpr rem_legacy

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Candidate := by
  constructor
  · intro rem i hi hout
    exact rem i hi (fun old => hout (.inl old))
  · intro rem
    exact Joint1001.remaining_iff.mp (restore_old rem)

theorem delta_disjoint_joint (i : Nat) (h : Delta i) : ¬Joint1001.Candidate i := by
  have old := (JointLast22No1855Exact.exact_delta i).mpr h
  rintro (prior|uv)
  · exact old.2.1 prior
  · rcases uv with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact avoid_delta_u t h
    · exact avoid_delta_v t h

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Candidate i) ↔ Delta i := by
  constructor
  · rintro ⟨_,out,old|delta⟩
    · exact (out old).elim
    · exact delta
  · intro h
    have old := (JointLast22No1855Exact.exact_delta i).mpr h
    exact ⟨old.1, delta_disjoint_joint i h, .inr h⟩

theorem combined_iff : Rest No1855.Candidate ↔ Rest Candidate :=
  Joint1001.remaining_iff.trans remaining_iff

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Candidate :=
  CollatzResidualBase0Rank0P53No1855.convergence_iff_remaining.trans combined_iff

#print axioms remaining_iff
#print axioms exact_delta
#print axioms convergence_iff
end JointGate2065
