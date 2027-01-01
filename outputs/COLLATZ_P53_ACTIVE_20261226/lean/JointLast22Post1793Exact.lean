import RebaseJointLast22GuardPost1793
import CollatzResidualBase0Rank0P53Phase1793_721
namespace JointLast22Post1793Exact
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open RebaseJointLast22GuardPost1793 (Cut)
open RebaseJointLast22GuardNo1873 (Delta)
set_option maxHeartbeats 6000000

theorem delta_phase (i : Nat) (h : Delta i) : i%2048 ≠ 1793 ∧ i%2048 ≠ 721 := by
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

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬ Post1793.Candidate i ∧ Cut i) ↔ Delta i := by
  constructor
  · rintro ⟨hl,ho,h|hk|hp⟩
    · exact (RebaseJointLast22GuardNo1873.exact_delta i).mp
        ⟨hl,fun hot => ho (.inl (.inl hot)),h⟩
    · exact (ho (.inl (.inr hk))).elim
    · exact (ho (.inr hp)).elim
  · intro h
    obtain ⟨hl,ho,hc⟩ := (RebaseJointLast22GuardNo1873.exact_delta i).mpr h
    obtain ⟨hk,hp⟩ := delta_phase i h
    refine ⟨hl,?_,.inl hc⟩
    rintro ((old|⟨t,rfl⟩)|⟨t,rfl⟩)
    · exact ho old
    · unfold No1873.k at hk
      omega
    · unfold No1793.p at hp
      omega

theorem convergence_iff : (∀ n : Nat, 0 < n → Converges n) ↔ Rest Cut :=
  CollatzResidualBase0Rank0P53Phase1793_721.convergence_iff_remaining.trans
    RebaseJointLast22GuardPost1793.remaining_iff

end JointLast22Post1793Exact
