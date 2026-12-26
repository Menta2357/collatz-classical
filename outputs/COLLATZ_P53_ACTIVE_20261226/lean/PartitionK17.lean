import LPortK17
import LNewK17
namespace PartitionK17
open Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
abbrev org := InputK17.org
def qt (q : Nat) := 668+6561*q
def vt (n : Nat) := 1316+2187*n
theorem oldHeight (t : Nat) : ¬HeightZero.Union (org t) := by
  have ex (v : Nat) : org t ≠ Exit167.a v := by
    unfold org InputK17.org Exit167.a
    omega
  intro h
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org HeightZero.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org HeightOne.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org HeightTwo.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org HeightThree.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org HeightFour.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org Lodd5.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org LBridge5.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org PreExp6.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org PreExp7.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org PreExp18.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e,_⟩|h
  · unfold org InputK17.org RBridge18.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · unfold org InputK17.org Out48Sis.org at e
    omega
  rcases (Or.comm.mp h) with ⟨w,e⟩|h
  · unfold org InputK17.org Out48Exp.org at e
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
  change Var167.Union (org t) at h
  rcases h with (((((((f|aa)|a)|b)|c)|d)|e)|g)
  · obtain ⟨r,w,_,z⟩ := f
    dsimp [org,InputK17.org,Mask167.A,Prog.at,Exit167.a] at z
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
theorem prior (t : Nat) : Cut (org t) ↔ LTwoK17.Union (org t) := by
  have fresh := (LR167.fresh (2+81*(131072+262144*t))).2
  rw [show LR167.a (2+81*(131072+262144*t))=org t by unfold org InputK17.org LR167.a; omega] at fresh
  have phase : org t %2048=167 := by unfold org InputK17.org; omega
  constructor
  · rintro ((c|j)|p|p)
    · exact (LTwoK17.splitAll c).resolve_left fresh
    · have := LTwoK17.phaseJ j
      omega
    · obtain ⟨w,e⟩ := p
      unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
      omega
    · obtain ⟨w,_,e⟩ := p
      unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
      omega
  · exact fun h => .inl (.inl ((LTwoK17.oldIff _).mpr (.inr h)))
theorem ofInput {t : Nat} (h : InputK17.Guard t) : Cut (org t) := by
  have a : InputK17.Candidate (org t) := .inr ⟨t,rfl,h⟩
  repeat first | exact a | left
theorem qtOld (n : Nat) (no : ¬InputK17.Guard (qt n)) (nz : n%8≠0) : ¬Cut (org (qt n)) := by
  intro hh
  have h := (prior _).mp hh
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org LTwoK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold qt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org PrefixK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    have bad := (PrefixK17.domain_iff w).mp b.1
    unfold qt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org PortK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold qt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org FreeK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold qt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org SwitchK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwitchK17.Domain at b
    unfold qt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org XC17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold XC17.Domain at b
    unfold qt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org LeftK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold LeftK17.Domain at b
    unfold qt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org SwapK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwapK17.Domain at b
    unfold qt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org ForwardK17.org at e; omega
    subst t
    rcases g.2 with ⟨w,d⟩|⟨w,d⟩ <;> unfold qt at d <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = qt n := by unfold org InputK17.org  at e; omega
    subst t
    exact no g
  exact oldHeight (qt n) h
theorem vtOld (n : Nat) (no : ¬InputK17.Guard (vt n)) : ¬Cut (org (vt n)) := by
  intro hh
  have h := (prior _).mp hh
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org LTwoK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold vt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org PrefixK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    have bad := (PrefixK17.domain_iff w).mp b.1
    unfold vt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org PortK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold vt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org FreeK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold vt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org SwitchK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwitchK17.Domain at b
    unfold vt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org XC17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold XC17.Domain at b
    unfold vt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org LeftK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold LeftK17.Domain at b
    unfold vt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org SwapK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwapK17.Domain at b
    unfold vt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org ForwardK17.org at e; omega
    subst t
    rcases g.2 with ⟨w,d⟩|⟨w,d⟩ <;> unfold vt at d <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = vt n := by unfold org InputK17.org  at e; omega
    subst t
    exact no g
  exact oldHeight (vt n) h

theorem onQ (q : Nat) : Cut (org (qt q)) ↔ q%8=0 ∨ InputK17.Guard (qt q) := by
  constructor
  · intro h
    by_cases b : q%8=0
    · exact .inl b
    · exact .inr (Classical.byContradiction fun no => qtOld q no b h)
  · rintro (z|g)
    · have e : FreeK17.Candidate (org (qt q)) := .inr ⟨qt q,rfl,9*(q/8),by unfold qt; omega⟩
      repeat first | exact e | left
    · exact ofInput g
theorem partition (q : Nat) (out : ¬Cut (org (qt q))) :
    q%8=2 ∨ q%8=3 ∨ q%8=6 ∨ q%8=7 := by
  have nz : q%8≠0 := fun h => out ((onQ q).mpr (.inl h))
  have no : ¬InputK17.Guard (qt q) := fun h => out (ofInput h)
  by_cases a : q%4=1
  · exfalso
    apply no
    refine ⟨0,InputK17.mid.at (qt q)+1,by simp,?_⟩
    dsimp [InputK17.mid,Prog.at,qt]
    omega
  by_cases b : q%8=4
  · exfalso
    apply no
    refine ⟨1,(InputK17.mid.at (qt q)+1)/2,?_,?_⟩ <;> dsimp [InputK17.mid,Prog.at,qt] <;> omega
  omega
end PartitionK17
