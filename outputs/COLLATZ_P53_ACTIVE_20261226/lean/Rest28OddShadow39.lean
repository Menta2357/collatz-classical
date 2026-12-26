import Rest28ShadowFresh
import Rest28Shadow39

namespace Rest28OddShadow39
open CentralBridge
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 0

private def a : Nat := 10976344567366118397
private def ad : Nat := 11673330234144325632

private theorem asEdge (t : Nat) :
    a+ad*t = JointGate92V7Last22Guard.edge22 (28+32*(1+2*t)) := by
  unfold a ad JointGate92V7Last22Guard.edge22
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

private theorem freshAffine (t : Nat) : LiveNow (a+ad*t) ∧ ¬K17FirstTwo.Candidate (a+ad*t) := by
  have hist := J22HistoricalGuardExact.edge_alive_fresh (28+32*(1+2*t))
  rw [←asEdge] at hist
  have ph : (a+ad*t)%2048≠167 := by unfold a ad; omega
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact hist.2 ((LTwoK17.oldIff _).mp old |>.resolve_right (fun h => ph (LTwoK17.phaseAll h)))
  · exact rest20 t (J22Rest20Phase33FiveLeaf.bridge_subset _ bridge)
  · exact rest20 t p20
  · obtain ⟨w,_,e⟩ := p28
    rw [asEdge] at e
    unfold JointGate92V7Last22Guard.edge22 J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
    omega
  · exact outsideDelta t delta
  · exact ph (JointK17.phase joint)
  · exact ph (phase167 first)


theorem fresh (w : Nat) :
    LiveNow (JointGate92V7Last22Guard.edge22 (28+32*(1+2*w))) ∧
      ¬K17FirstTwo.Candidate (JointGate92V7Last22Guard.edge22 (28+32*(1+2*w))) := by
  rw [←asEdge]
  exact freshAffine w

theorem freshOfOdd (v : Nat) (odd : v%2=1) :
    LiveNow (JointGate92V7Last22Guard.edge22 (28+32*v)) ∧
      ¬K17FirstTwo.Candidate (JointGate92V7Last22Guard.edge22 (28+32*v)) := by
  rw [show v=1+2*(v/2) by omega]
  exact fresh (v/2)

def parameter39 (t : Nat) := 716150285673+1099511627776*t

theorem fresh39 (t : Nat) :
    LiveNow (Rest28Shadow39.a+Rest28Shadow39.ad*t) ∧
      ¬K17FirstTwo.Candidate (Rest28Shadow39.a+Rest28Shadow39.ad*t) := by
  rw [show Rest28Shadow39.a+Rest28Shadow39.ad*t =
      JointGate92V7Last22Guard.edge22 (28+32*parameter39 t) by
    unfold Rest28Shadow39.a Rest28Shadow39.ad JointGate92V7Last22Guard.edge22 parameter39
    omega]
  exact freshOfOdd _ (by unfold parameter39; omega)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Rest28Shadow39.Candidate i) ↔
      Rest28Shadow39.Extra i := by
  constructor
  · exact fun h => ((Rest28Shadow39.exact_delta i).mp h).2.2
  · rintro ⟨t,g,rfl⟩
    exact ⟨(fresh39 t).1,(fresh39 t).2,.inr ⟨t,g,rfl⟩⟩

def embed82 (t : Nat) := 1345093339120+8796093022208*t

theorem guard82 (t : Nat) : Rest28Shadow39.Guard (embed82 t) := by
  unfold Rest28Shadow39.Guard ReverseAdaptiveQ64.Guard
  refine ⟨0,Rest28Shadow39.m (embed82 t)+1,by simp,?_⟩
  apply Or.inl
  simp only [Nat.pow_zero,Nat.one_mul]
  unfold Rest28Shadow39.m embed82
  omega

theorem includes82 (i : Nat) (h : Rest28ShadowCRT.Extra i) : Rest28Shadow39.Extra i := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨embed82 t,guard82 t,?_⟩
  unfold embed82 Rest28Shadow39.a Rest28Shadow39.ad Rest28ShadowCRT.a Rest28ShadowCRT.ad
  omega

end Rest28OddShadow39
