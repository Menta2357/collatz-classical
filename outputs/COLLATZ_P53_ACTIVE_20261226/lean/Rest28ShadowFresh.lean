import Rest28ShadowCRT

namespace Rest28ShadowFresh
open CentralBridge
open RebaseJointLast22GuardNo1873 (Delta)
open Rest28ShadowCRT (a ad Extra Candidate)

set_option maxHeartbeats 0

def v (t : Nat) := 1478945766807202529682793 + 9671406556917033397649408*t

private theorem asEdge (t : Nat) :
    a+ad*t = JointGate92V7Last22Guard.edge22 (28+32*v t) := by
  unfold a ad JointGate92V7Last22Guard.edge22 v
  omega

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
    · rw [asEdge] at e
      unfold JointGate92V7Last22Guard.edge22 at e
      exact g.2 (by omega)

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

theorem fresh (t : Nat) : LiveNow (a+ad*t) ∧ ¬K17FirstTwo.Candidate (a+ad*t) := by
  have hist := J22HistoricalGuardExact.edge_alive_fresh (28+32*v t)
  rw [←asEdge] at hist
  have ph : (a+ad*t)%2048≠167 := by unfold a ad; omega
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact hist.2 ((LTwoK17.oldIff _).mp old |>.resolve_right (fun h => ph (LTwoK17.phaseAll h)))
  · exact rest20 t (J22Rest20Phase33FiveLeaf.bridge_subset _ bridge)
  · exact rest20 t p20
  · obtain ⟨w,_,e⟩ := p28
    rw [asEdge] at e
    unfold JointGate92V7Last22Guard.edge22 J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad v at e
    omega
  · exact outsideDelta t delta
  · exact ph (JointK17.phase joint)
  · exact ph (phase167 first)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · exact fun h => ((Rest28ShadowCRT.exact_delta i).mp h).2.2
  · rintro ⟨t,rfl⟩
    exact ⟨(fresh t).1,(fresh t).2,.inr ⟨t,rfl⟩⟩

end Rest28ShadowFresh
