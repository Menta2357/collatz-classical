import JointLast22Post1793Exact
import CollatzResidualBase0Rank0P53No1855

namespace JointLast22No1855Exact
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open RebaseJointLast22GuardNo1873 (Delta)
set_option maxHeartbeats 6000000

def Cut (i : Nat) := RebaseJointLast22GuardPost1793.Cut i ∨ No1855.Cut i

private theorem phaseAvoid (i : Nat) (h : i%2048=1001 ∨ i%2048=149)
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

theorem delta_phase (i : Nat) (h : Delta i) : i%2048 ≠ 1855 := by
  rcases h with (v7|six|nine)|j2
  · have H := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] <;> omega
  · rcases j2 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    · unfold JointGate92V7Bridge6_22.target
      omega
    · unfold JointGate92V7Bridge6_22.target3
      omega
    · unfold JointGate92V7Bridge6_22.target6
      omega
    · unfold JointGate92V7Bridge6_22.target54
      omega
    · unfold JointGate92V7Bridge6_22.target86
      omega
    · unfold JointGate92V7Bridge6_22.target118
      omega
    · unfold JointGate92V7Last22Guard.edge22
      omega


private theorem source (i : Nat) (hl : LiveNow i) (hOld : ¬ No1855.Candidate i)
    (hp : i%2048=1001 ∨ i%2048=149) (rest : Rest Cut) : Transfer i := by
  apply rest i hl
  rintro ((hr|hk|hx)|hq)
  · exact phaseAvoid i hp (fun x => hOld (.inl (.inl (.inl (.inl x))))) hr
  · exact hOld (.inl (.inl (.inr hk)))
  · exact hOld (.inl (.inr hx))
  · exact hOld (.inr hq)

theorem restore_joint : Rest RebaseJointLast22GuardPost1793.Cut ↔ Rest Cut := by
  constructor
  · intro hn i hi hout
    exact hn i hi (fun z => hout (.inl z))
  · intro rest i hi hout
    by_cases hq : No1855.Cut i
    · obtain ⟨t,rfl⟩ := hq
      have hu := No1855.available_u t
      have hv := No1855.available_v t
      exact No1855.route t
        (source _ hu.1 hu.2 (by left; unfold No1855.u; omega) rest)
        (source _ hv.1 hv.2 (by right; unfold No1855.v; omega) rest)
    · exact rest i hi (fun z => z.elim hout hq)

theorem remaining_iff : CollatzResidualBase0Rank0P53No1855.Remaining0 ↔ Rest Cut :=
  No1855.remaining_iff.symm.trans (RebaseJointLast22GuardPost1793.remaining_iff.trans restore_joint)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ No1855.Candidate i ∧ Cut i) ↔ Delta i := by
  constructor
  · rintro ⟨hl,ho,h|hq⟩
    · exact (JointLast22Post1793Exact.exact_delta i).mp ⟨hl,fun hot => ho (.inl hot),h⟩
    · exact (ho (.inr hq)).elim
  · intro h
    obtain ⟨hl,ho,hc⟩ := (JointLast22Post1793Exact.exact_delta i).mpr h
    have hq := delta_phase i h
    refine ⟨hl,?_,.inl hc⟩
    rintro (old|⟨t,rfl⟩)
    · exact ho old
    · unfold No1793.q at hq
      omega

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
   CollatzResidualBase0Rank0P53No1855.convergence_iff_remaining.trans remaining_iff

end JointLast22No1855Exact
