import Rest28ShadowFresh
import Rest28Shadow39

namespace NexoEvenRest28FreshBase
open CentralBridge
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 0

private def a : Nat := 5139679450293955581
private def ad : Nat := 11673330234144325632

private theorem asEdge (t : Nat) :
    a+ad*t = JointGate92V7Last22Guard.edge22 (28+32*(2*t)) := by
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

theorem freshAffine (t : Nat) (ng : ¬J22Rest28Phase33Q64.Guard t) : LiveNow (a+ad*t) ∧ ¬K17FirstTwo.Candidate (a+ad*t) := by
  have hist := J22HistoricalGuardExact.edge_alive_fresh (28+32*(2*t))
  rw [←asEdge] at hist
  have ph : (a+ad*t)%2048≠167 := by unfold a ad; omega
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact hist.2 ((LTwoK17.oldIff _).mp old |>.resolve_right (fun h => ph (LTwoK17.phaseAll h)))
  · exact rest20 t (J22Rest20Phase33FiveLeaf.bridge_subset _ bridge)
  · exact rest20 t p20
  · obtain ⟨w,hg,e⟩ := p28
    unfold a ad J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
    have he : t=w := by omega
    exact ng (he.symm ▸ hg)
  · exact outsideDelta t delta
  · exact ph (JointK17.phase joint)
  · exact ph (phase167 first)



theorem guard0 : ¬J22Rest28Phase33Q64.Guard 0 := by
  rintro ⟨u,n,d,hq,hd,ht⟩
  have U : u=22028512776896808 := by unfold J22Rest28Phase33Q64.q at hq; omega
  rw [U] at hd
  cases n with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at hd ht
    unfold ReverseQ64.Terminal at ht
    omega
  | succ n =>
    rw [Nat.pow_succ, Nat.mul_assoc] at hd
    have H : 4^n*(4*d) = 4*(4^n*d) := by ac_rfl
    rw [H] at hd
    omega
theorem zero : LiveNow 5139679450293955581 ∧ ¬K17FirstTwo.Candidate 5139679450293955581 := by
  exact freshAffine 0 guard0
#print axioms freshAffine
#print axioms zero
end NexoEvenRest28FreshBase
