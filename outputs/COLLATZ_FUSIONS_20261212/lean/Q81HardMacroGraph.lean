import Q81PhaseThreeInjective

namespace CollatzCharacterBridge.Q81HardMacroGraph

open StagedCylinder (Segment compose)
open Q81PhaseThreeInjective (PhaseEdge)

set_option maxHeartbeats 1400000

/-- A real four-return block, including the two ones preceding the
unpaid strong link. Its witnesses belong to the same physical history. -/
def HardEdge (N H Q : Nat) : Prop :=
  ∃ V Z, H<6*N ∧ H%3≠0 ∧ 2*N+1≤V ∧ 4*Q<9*N ∧
    Segment H V 1 2 1 ∧ Segment V Z 2 2 5 ∧ Segment Z Q 1 3 1

/-- Prefer a hard predecessor where one is present. A physical ordinary
edge may enter this graph only once its competing alternative is ruled out. -/
def Edge (N x z : Nat) : Prop :=
  (PhaseEdge x z ∧ ¬∃ H, HardEdge N H z) ∨ HardEdge N x z

/-- This predicate carries the arithmetic of an observed low edge,
including a valuation three in any phase. -/
def SmallEdge (x y : Nat) : Prop :=
  2*y=3*x+1 ∨ 4*y=3*x+1 ∨ 8*y=3*x+1

theorem hard_book {N H Q : Nat} (hard : HardEdge N H Q) : Segment H Q 4 7 103 := by
  obtain ⟨_,_,_,_,_,_,head,middle,last⟩ := hard
  exact compose (compose head middle) last

theorem hard_phase {N H Q : Nat} (hard : HardEdge N H Q) :
    Q%81=47 ∧ Q%9=2 := by
  have book : 128*Q=81*H+103 := (hard_book hard).book
  omega

theorem phase_excludes_hard {N Q : Nat} (phase : Q%81≠47) :
    ¬∃ H, HardEdge N H Q := by
  rintro ⟨H,hard⟩
  exact phase (hard_phase hard).1

private theorem target_nonzero {x y : Nat} (last : SmallEdge x y) : y%3≠0 := by
  rcases last with h|h|h <;> omega

private theorem small_to_one {x y : Nat} (last : SmallEdge x y) (phase : y%3=1) :
    4*y=3*x+1 := by
  rcases last with h|h|h <;> omega

private theorem twoBeforeEight {T U V : Nat} (e : SmallEdge T U)
    (uBook : 4*U+1=3*V) (tNonzero : T%3≠0) (vPhase : V%3=1) :
    T+1=2*V := by
  rcases e with h|h|h <;> omega

private theorem highPredecessorPhase {N P A V : Nat} (e : SmallEdge P A)
    (inside : P<6*N) (tall : 2*N+1≤V) (book : 3*A+5=8*V) : A%3=2 := by
  rcases e with h|h|h <;> omega

private theorem forbiddenThirdPhase {A V : Nat} (aPhase : A%3=2)
    (aBook : 3*A+5=8*V) : V%9=7 := by omega

/-- An ordinary real edge with four retained low edges before it
cannot meet the terminal of a hard block inside the protected band. -/
theorem ordinary_not_hard {N P A T U W Q : Nat}
    (within : P<6*N) (e0 : SmallEdge P A) (e1 : SmallEdge A T)
    (e2 : SmallEdge T U) (e3 : SmallEdge U W) (last : PhaseEdge W Q) :
    ¬∃ H, HardEdge N H Q := by
  rintro ⟨H,hard⟩
  have qPhase := (hard_phase hard).2
  obtain ⟨V,Z,_,hNonzero,vBig,_,head,ones,cut⟩ := hard
  have vBook : 4*V=3*H+1 := head.book
  have zBook : 4*Z=9*V+5 := ones.book
  have qBook : 8*Q=3*Z+1 := cut.book
  have vPhase : V%3=1 := by omega
  have vNotSeven : V%9≠7 := by omega
  rcases last with ⟨_,_,last⟩|last|⟨allowed,last⟩
  · have wBook : 16*W=9*V+1 := by omega
    have wPhase : W%3=1 := by omega
    have wPrev := small_to_one e3 wPhase
    have uBook : 4*U+1=3*V := by omega
    have tNonzero := target_nonzero e1
    have tBook := twoBeforeEight e2 uBook tNonzero vPhase
    have tPhase : T%3=1 := by omega
    have tPrev := small_to_one e1 tPhase
    have aBook : 3*A+5=8*V := by omega
    have aPhase := highPredecessorPhase e0 within vBig aBook
    exact vNotSeven (forbiddenThirdPhase aPhase aBook)
  · omega
  · have same : W=Z := by omega
    subst W
    rcases allowed with allowed|allowed <;> omega

theorem predecessor_unique {N x y z : Nat} (left : Edge N x z) (right : Edge N y z) :
    x=y := by
  rcases left with ⟨p,hp⟩|p <;> rcases right with ⟨q,hq⟩|q
  · exact Q81PhaseThreeInjective.predecessor_unique p q
  · exact False.elim (hp ⟨y,q⟩)
  · exact False.elim (hq ⟨x,p⟩)
  · have first : 128*z=81*x+103 := (hard_book p).book
    have second : 128*z=81*y+103 := (hard_book q).book
    omega

private theorem target_of_edge {N x y : Nat} (step : Edge N x y) :
    y%3≠0 := by
  rcases step with ⟨ordinary,_⟩|hard
  · rcases ordinary with ⟨_,_,h⟩|h|⟨_,h⟩ <;> omega
  · have phase := (hard_phase hard).2
    omega

/-- A trace counts physical blocks, with a hard block consuming four
odd returns. Since each checkpoint has a unique permitted predecessor,
a multiple-of-three root prevents all repeats. -/
theorem rooted_injective {N n : Nat} {Y : Nat → Nat} (root : Y 0%3=0)
    (trail : ∀ i<n, Edge N (Y i) (Y (i+1))) :
    ∀ i≤n, ∀ j≤n, Y i=Y j → i=j := by
  intro i
  induction i with
  | zero =>
    intro _ j jn eq
    cases j with
    | zero => rfl
    | succ j =>
      have last := target_of_edge (trail j (by omega))
      rw [←eq] at last
      exact False.elim (last root)
  | succ i ih =>
    intro ineq j jn eq
    cases j with
    | zero =>
      have last := target_of_edge (trail i (by omega))
      rw [eq] at last
      exact False.elim (last root)
    | succ j =>
      have left := trail i (by omega)
      have right := trail j (by omega)
      rw [eq] at left
      exact congrArg Nat.succ (ih (by omega) j (by omega) (predecessor_unique left right))

end CollatzCharacterBridge.Q81HardMacroGraph
