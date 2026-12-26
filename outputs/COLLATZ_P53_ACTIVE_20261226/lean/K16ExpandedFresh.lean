import ExpandedK16

namespace K16ExpandedFresh
open Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
open RebaseJointLast22GuardNo1873 (Delta)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem oldHeight (u : Nat) : ¬HeightZero.Union (A.at u) := by
  have ex (v : Nat) : A.at u ≠ Exit167.a v := by
    dsimp [A,Prog.at, Exit167.a]
    omega
  intro h
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, HeightZero.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, HeightOne.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, HeightTwo.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, HeightThree.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, HeightFour.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, Lodd5.org, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, LBridge5.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, PreExp6.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, PreExp7.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, PreExp18.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · dsimp [A,Prog.at, RBridge18.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · dsimp [A,Prog.at, Out48Sis.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · dsimp [A,Prog.at, Out48Exp.org] at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,_,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,_,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,_,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,_,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨k,w,_,e⟩|h
  · exact ex _ e
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · exact ex _ e
  change Var167.Union (A.at u) at h
  rcases h with (((((((f|aa)|a)|b)|c)|d)|e)|g)
  · obtain ⟨r,w,_,z⟩ := f
    dsimp [A,Mask167.A,Prog.at,Exit167.a] at z
    omega
  · obtain ⟨w,z⟩ := aa
    exact ex _ z
  · obtain ⟨w,z⟩ := a
    exact ex _ z
  · obtain ⟨w,z⟩ := b
    exact ex _ z
  · obtain ⟨w,z⟩ := c
    exact ex _ z
  · obtain ⟨w,z⟩ := d
    exact ex _ z
  · obtain ⟨r,_,w,z⟩ := e
    exact ex _ z
  · obtain ⟨r,_,w,z⟩ := g
    exact ex _ z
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


private theorem separate17 (u t : Nat) : A.at u ≠ InputK17.org t := by
  dsimp [A,Prog.at,InputK17.org]
  omega

private theorem outsideUnion (u : Nat) : ¬LTwoK17.Union (A.at u) := by
  intro h
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e
  rcases (Or.comm.mp h) with ⟨t,e,_⟩|h
  · exact separate17 u t e

  exact oldHeight u h

private theorem phaseA (u : Nat) : (A.at u)%2048=167 := by
  dsimp [A,Prog.at]
  omega

theorem fresh (u : Nat) : LiveNow (A.at u) ∧ ¬K17FirstTwo.Candidate (A.at u) := by
  have hist := LR167.fresh (5308418+10616832*u)
  rw [show LR167.a (5308418+10616832*u)=A.at u by dsimp [LR167.a,A,Prog.at]; omega] at hist
  have phase := phaseA u
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact ((LTwoK17.oldIff _).mp old).elim hist.2 (outsideUnion u)
  · have := LTwoK17.phaseJ bridge
    omega
  · obtain ⟨w,e⟩ := p20
    have := congrArg (fun x : Nat => x%2048) e
    dsimp [A,Prog.at,J22Rest20Phase33FiveLeaf.a,J22Rest20Phase33FiveLeaf.ad] at this
    omega
  · obtain ⟨w,_,e⟩ := p28
    have := congrArg (fun x : Nat => x%2048) e
    dsimp [A,Prog.at,J22Rest28Phase33Q64.a,J22Rest28Phase33Q64.ad] at this
    omega
  · exact delta_not167 _ delta phase
  · rcases joint with ⟨t,e,_⟩|⟨t,e,_⟩
    · exact separate17 u t e
    · exact separate17 u t e
  · rcases first with (⟨n,e⟩|⟨n,e⟩|⟨n,e,_⟩|⟨n,e⟩)|⟨n,e⟩
    · exact separate17 u _ e
    · exact separate17 u _ e
    · exact separate17 u _ e
    · exact separate17 u _ e
    · exact separate17 u _ e

def Extra (i : Nat) : Prop :=
  ∃ u h a b t, i=A.at u ∧ ExpandedK16.Domain u h a b t

def Candidate (i : Nat) : Prop := K17FirstTwo.Candidate i ∨ Extra i
def RemainingCandidate : Prop := Rest Candidate

theorem keep_leaf (i : Nat) (old : ¬K17FirstTwo.Candidate i) (off : i%2048≠167) :
    ¬Candidate i := by
  rintro (h|⟨u,h,a,b,t,rfl,dom⟩)
  · exact old h
  · exact off (phaseA u)

theorem pay (rem : RemainingCandidate) (u h a b t : Nat)
    (dom : ExpandedK16.Domain u h a b t) : Transfer (A.at u) :=
  ExpandedK16.transfer u h a b t dom
    (fun j live old off _ => rem j live (keep_leaf j old off))

theorem remaining_iff : K17FirstTwo.Remaining0 ↔ RemainingCandidate := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live old
    by_cases h : Extra i
    · obtain ⟨u,h,a,b,t,rfl,dom⟩ := h
      exact pay rem u h a b t dom
    · exact rem i live (fun z => z.elim old h)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidate :=
  K17FirstTwo.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,old|extra⟩
    · exact (out old).elim
    · exact extra
  · rintro ⟨u,h,a,b,t,rfl,dom⟩
    exact ⟨(fresh u).1,(fresh u).2,.inr ⟨u,h,a,b,t,rfl,dom⟩⟩

end K16ExpandedFresh
