import CollatzResidualBase0Rank0P53K17J22Mature
import JointGate2065

namespace Gate92V7OnMature
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open RebaseJointLast22GuardNo1873 (Delta)
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)

set_option maxHeartbeats 0

def Candidate (i : Nat) : Prop := Cut i ∨ Delta i
def RemainingCandidate : Prop := Rest Candidate

theorem restrict (rem : Rest Cut) : RemainingCandidate :=
  fun i live outside => rem i live (fun h => outside (.inl h))

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Cut i ∧ Candidate i) ↔ Delta i ∧ ¬Cut i := by
  constructor
  · rintro ⟨_,out,old|delta⟩
    · exact (out old).elim
    · exact ⟨delta,out⟩
  · rintro ⟨delta,out⟩
    have live := ((JointGate2065.exact_delta i).mpr delta).1
    exact ⟨live,out,.inr delta⟩

private theorem delta_not167 (i : Nat) (h : Delta i) : i%2048 ≠ 167 := by
  rcases h with (v7|six|nine)|j22
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] <;> omega
  · rcases j22 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega

theorem restriction_gap (i : Nat) (live : LiveNow i) (outside : ¬Joint1001.Candidate i)
    (u : LTwoK17.Union i) :
    LiveNow i ∧ ¬JointGate2065.Candidate i ∧ Candidate i := by
  have phase := LTwoK17.phaseAll u
  refine ⟨live,?_,.inl (.inl (.inl ((LTwoK17.oldIff i).mpr (.inr u))))⟩
  rintro (old|delta)
  · exact outside old
  · exact delta_not167 i delta phase

theorem witness :
    ∃ i, LiveNow i ∧ ¬JointGate2065.Candidate i ∧ Candidate i := by
  let i := Exit167.a 1
  have fam : Full167.Family i := (Full167.parametrization i).mpr ⟨0,rfl⟩
  have live := (Full167.exact_delta i).mpr fam
  have u : LTwoK17.Union i := by
    repeat first | exact fam | apply Or.inl
  exact ⟨i,restriction_gap i live.1 live.2.1 u⟩

end Gate92V7OnMature
