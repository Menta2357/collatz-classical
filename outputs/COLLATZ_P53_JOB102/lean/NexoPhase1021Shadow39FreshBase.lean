import NexoPhase1021Live

namespace NexoPhase1021Shadow39FreshBase
open CentralBridge
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 0

private def a : Nat := 1125899906841597
private def ad : Nat := 0

private theorem sep (t b d s : Nat) (lt : b<d)
    (diff : a%Nat.gcd ad d ≠ b%Nat.gcd ad d) (eq : a+ad*t=b+d*s) : False := by
  apply P53Three.affineAvoid (t:=t) diff
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

private theorem outsideV7 (t : Nat) : ¬PortV7TerminalWideUnion.Candidate (a+ad*t) := by
  rintro (terminal|⟨r,m,s,_,e⟩)
  · rcases terminal with ((((⟨s,e⟩|⟨s,e⟩)|⟨s,_,e⟩)|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩)
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
  · exact sep t _ _ (r+m*s) (by decide) (by decide +kernel) e

private theorem outsideDelta (t : Nat) : ¬Delta (a+ad*t) := by
  rintro ((v7|six|rank)|recent)
  · exact outsideV7 t v7
  · obtain ⟨p,s,e⟩ := six
    have phase := congrArg (fun i : Nat => i%2048) e
    cases p <;> simp only [a,ad,SixGate.origin] at phase <;> omega
  · obtain ⟨p,s,e⟩ := rank
    have phase := congrArg (fun i : Nat => i%2048) e
    cases p <;> simp only [a,ad,RankGate.origin] at phase <;> omega
  · rcases recent with ((⟨s,_,e⟩|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩)|⟨s,g,e⟩
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · unfold a ad JointGate92V7Last22Guard.edge22 at e
      omega

private theorem phase167 {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (h|h|h|h)|⟨n,rfl⟩
  · exact V16K17.phase h
  · exact XHK17.phase h
  · exact PortXHK17.phase h
  · exact FiveXHK17.phase h
  · unfold PartitionK17.org InputK17.org
    omega

private theorem rest20 (t : Nat) : ¬J22Rest20Phase33FiveLeaf.Proposed (a+ad*t) := by
  rintro ⟨w,e⟩
  unfold a ad J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
  omega


theorem fresh : LiveNow 1125899906841597 ∧ ¬K17FirstTwo.Candidate 1125899906841597 := by
  have hist := NexoPhase1021Live.livePhase ⟨1125899906841597,0⟩ 0 (by decide +kernel) (by decide +kernel) (by decide)
  change LiveNow 1125899906841597 ∧ ¬Joint1001.Candidate 1125899906841597 at hist
  have ph : 1125899906841597%2048≠167 := by decide
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact hist.2 ((LTwoK17.oldIff _).mp old |>.resolve_right (fun h => ph (LTwoK17.phaseAll h)))
  · exact rest20 0 (J22Rest20Phase33FiveLeaf.bridge_subset _ bridge)
  · exact rest20 0 p20
  · obtain ⟨w,_,e⟩ := p28
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
    omega
  · exact outsideDelta 0 delta
  · exact ph (JointK17.phase joint)
  · exact ph (phase167 first)
#print axioms fresh
end NexoPhase1021Shadow39FreshBase
