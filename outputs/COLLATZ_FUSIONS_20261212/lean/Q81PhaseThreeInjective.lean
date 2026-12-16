import Q81NoLowCycle

namespace CollatzCharacterBridge.Q81PhaseThreeInjective

open StagedCylinder (Segment)
open Front4bQ81C7Next (X)

/-- The two source phases where an exponent three preserves backward
uniqueness among physical returns after the initial root. -/
def AllowedThree (x : Nat) : Prop := x%3=1 ∨ x%9=2

def LimitedEdge (x y : Nat) : Prop :=
  2*y=3*x+1 ∨ 4*y=3*x+1 ∨ (AllowedThree x ∧ 8*y=3*x+1)

def PhaseEdge (x y : Nat) : Prop :=
  (x%3≠0 ∧ x%9≠7 ∧ 2*y=3*x+1) ∨ 4*y=3*x+1 ∨ (AllowedThree x ∧ 8*y=3*x+1)

def Follows (edge : Nat → Nat → Prop) (x n : Nat) : Prop :=
  ∀ i<n, edge (orbit x i) (orbit x (i+1))

theorem predecessor_unique {x y z : Nat} (p : PhaseEdge x z) (q : PhaseEdge y z) :
    x=y := by
  rcases p with ⟨px,px9,p⟩|p|⟨px,p⟩ <;>
    rcases q with ⟨qy,qy9,q⟩|q|⟨qy,q⟩
  · omega
  · omega
  · rcases qy with qy|qy <;> omega
  · omega
  · omega
  · omega
  · rcases px with px|px <;> omega
  · omega
  · omega

theorem target_not_multiple_three {x y : Nat} (edge : LimitedEdge x y) : y%3≠0 := by
  rcases edge with edge|edge|⟨_,edge⟩ <;> omega

theorem target_not_seven {x y z : Nat} (pre : LimitedEdge x y) (last : LimitedEdge y z) :
    z%9≠7 := by
  have yPhase := target_not_multiple_three pre
  rcases last with last|last|⟨_,last⟩ <;> omega

theorem auto_phase_after_two {x n : Nat} (trail : Follows LimitedEdge x n)
    (firstTwo : ∀ i<n, i<2 → PhaseEdge (orbit x i) (orbit x (i+1))) :
    Follows PhaseEdge x n := by
  intro i within
  by_cases first : i<2
  · exact firstTwo i within first
  have penult := trail (i-2) (by omega)
  have last := trail (i-1) (by omega)
  rw [show i-2+1=i-1 by omega] at penult
  rw [show i-1+1=i by omega] at last
  have nonzero := target_not_multiple_three last
  have seven := target_not_seven penult last
  rcases trail i within with h|h|h
  · exact Or.inl ⟨nonzero,seven,h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem appendPath {edge : Nat → Nat → Prop} {x y m n : Nat}
    (pre : Follows edge x m) (terminal : orbit x m=y)
    (tail : Follows edge y n) : Follows edge x (m+n) := by
  intro i within
  by_cases early : i<m
  · exact pre i early
  have left : m+(i-m)=i := by omega
  have right : m+(i-m+1)=i+1 := by omega
  have stepAt := tail (i-m) (by omega)
  rw [←terminal,←orbit_add,←orbit_add,left,right] at stepAt
  exact stepAt

theorem rooted_injective {x n : Nat} (root : x%3=0) (trail : Follows PhaseEdge x n) :
    ∀ i≤n, ∀ j≤n, orbit x i=orbit x j → i=j := by
  have impossible (z : Nat) (edge : PhaseEdge z x) : False := by
    rcases edge with ⟨_,_,h⟩|h|⟨_,h⟩ <;> omega
  intro i
  induction i with
  | zero =>
    intro _ j jn eq
    cases j with
    | zero => rfl
    | succ j =>
      have last := trail j (by omega)
      have endpoint : orbit x (j+1)=x := eq.symm
      rw [endpoint] at last
      exact False.elim (impossible _ last)
  | succ i ih =>
    intro ineq j jn eq
    cases j with
    | zero =>
      have last := trail i (by omega)
      have endpoint : orbit x (i+1)=x := eq
      rw [endpoint] at last
      exact False.elim (impossible _ last)
    | succ j =>
      have left := trail i (by omega)
      have right := trail j (by omega)
      rw [eq] at left
      exact congrArg Nat.succ (ih (by omega) j (by omega) (predecessor_unique left right))

private theorem historic_front {t F : Nat}
    (origin : Segment (Front4bRowC7.seed t) F 60 94 253163701604367108480427299121) :
    0<F ∧ F%2=1 ∧ F%8=1 ∧ F%9=7 := by
  have literal := Front4bT61S3.history60 (29+32*Front4bRowC7.parameter t)
  have exactF := (A2Header.physical_endpoint origin.physical).symm.trans
    (A2Header.physical_endpoint literal.physical)
  rw [exactF]
  simp only [Front4bT61S3.checkpoint60,Front4bRowC7.parameter,P5CompensationMeetings.Affine.at,
    Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

/-- Reuse the exact historical segment through T60 and its low suffix to
X. The virtual predecessor of T60 is used only to establish injectivity. -/
theorem q81_prefix_injective (t n : Nat) (tail : Follows LimitedEdge (X t) n) :
    ∀ i≤n, ∀ j≤n, orbit (X t) i=orbit (X t) j → i=j := by
  obtain ⟨F,origin,lead,low⟩ := Q81NoLowCycle.trailBeforeX t
  obtain ⟨fp,fo,fe,fn⟩ := historic_front origin
  let root := (4*F-1)/3
  have rootPos : 0<root := by dsimp only [root]; omega
  have rootOdd : root%2=1 := by dsimp only [root]; omega
  have rootThree : root%3=0 := by dsimp only [root]; omega
  have rootBook : 4*F=3*root+1 := by dsimp only [root]; omega
  have source : Segment root F 1 2 1 := ⟨A2Header.Physical.edge rootPos rootOdd fp fo
    (by decide) rootBook.symm,rootBook⟩
  have reachF := A2Header.physical_endpoint source.physical
  have reachX : orbit root 8=X t := by
    rw [show (8:Nat)=1+7 by decide,orbit_add,reachF]
    exact A2Header.physical_endpoint lead.physical
  have one : Follows LimitedEdge root 1 := by
    intro i hi
    have iz : i=0 := by omega
    subst i
    change LimitedEdge root (orbit root 1)
    rw [reachF]
    exact Or.inr (Or.inl rootBook)
  have seven : Follows LimitedEdge F 7 := by
    intro i hi
    rcases low i hi with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have all : Follows LimitedEdge root (8+n) :=
    appendPath (appendPath one reachF seven) reachX tail
  have eF : 4*orbit F 1=3*F+1 := by
    rcases low 0 (by decide) with h|h
    · change 2*orbit F 1=3*F+1 at h
      have odd := orbit_odd F fo 1
      omega
    · exact h
  have phase := auto_phase_after_two all (by
    intro i _ small
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with iz|io
    · subst i
      change PhaseEdge root (orbit root 1)
      rw [reachF]
      exact Or.inr (Or.inl rootBook)
    · subst i
      rw [orbit_add,reachF]
      exact Or.inr (Or.inl eF))
  intro i ineq j jn eq
  have lifted : orbit root (8+i)=orbit root (8+j) := by
    rw [orbit_add,orbit_add,reachX]
    exact eq
  have pair := rooted_injective rootThree phase (8+i) (by omega) (8+j) (by omega) lifted
  omega

end CollatzCharacterBridge.Q81PhaseThreeInjective
