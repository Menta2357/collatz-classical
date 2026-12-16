import Q81GrowingWeak
import Q81B8StrictStitch

namespace CollatzCharacterBridge.F1C7Labels

open StagedCylinder (Segment compose)

set_option maxHeartbeats 600000

/-- The first open short exit from the high Q81 c=7 residual keeps the
original source book and remains above the old high pivot. -/
theorem one_high {N H Q j S B R : Nat} (large : 32 ≤ N)
    (range : 8*N ≤ Q) (ceiling : H < 9*N) (phase : Q%27 = 2)
    (fromN : Segment N H j S B) (fromH : Segment H Q 5 8 485)
    (one : Segment Q R 1 1 1) :
    Segment H R 6 9 1711 ∧
    Segment N R (j+6) (S+9) (3^6*B+2^S*1711) ∧
    Q < R ∧ H < R ∧ 12*N < R ∧ R%27 = 17 ∧
    ¬Front4bB8Debt.Admitted N R := by
  have localBook : 2*R = 3*Q+1 := one.book
  have bridge : Segment H R 6 9 1711 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose fromH one)
  have whole : Segment N R (j+6) (S+9) (3^6*B+2^S*1711) :=
    compose fromN bridge
  refine ⟨bridge,whole,by omega,by omega,by omega,by omega,?_⟩
  intro admit
  exact (by omega : ¬R < 8*N) admit.2.1

/-- After one dose and a one, the intermediate height fits B8 but its
phase does not. The terminal is above the old high pivot. -/
theorem two_one_high {N H Q A E j S B : Nat} (large : 32 ≤ N)
    (range : 8*N ≤ Q) (belowH : Q < H) (ceiling : H < 9*N)
    (phase : Q%27 = 2)
    (fromN : Segment N H j S B) (fromH : Segment H Q 5 8 485)
    (two : Segment Q A 1 2 1) (one : Segment A E 1 1 1) :
    Segment Q E 2 3 7 ∧ Segment H E 7 11 6157 ∧
    Segment N E (j+7) (S+11) (3^7*B+2^S*6157) ∧
    6*N < A ∧ A < 8*N ∧ A%9 = 4 ∧
    Q < E ∧ H < E ∧ 9*N < E ∧ E%27 = 20 ∧
    ¬Front4bB8Debt.Admitted N A ∧
    ¬Front4bB8Debt.Admitted N E := by
  have first : 4*A = 3*Q+1 := two.book
  have last : 2*E = 3*A+1 := one.book
  have connector : Segment Q E 2 3 7 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose two one)
  have book : 8*E = 9*Q+7 := connector.book
  have bridge : Segment H E 7 11 6157 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose fromH connector)
  have whole : Segment N E (j+7) (S+11) (3^7*B+2^S*6157) :=
    compose fromN bridge
  have upperQ : Q < 9*N := by omega
  have aLow : 6*N < A := by omega
  have aHigh : A < 8*N := by omega
  have aPhase : A%9 = 4 := by
    clear large range belowH ceiling fromN fromH two one last connector book bridge whole upperQ aLow aHigh
    omega
  have qBelow : Q < E := by omega
  have eLow : 9*N < E := by omega
  have hBelow : H < E := by omega
  have ePhase : E%27 = 20 := by
    clear large range belowH ceiling fromN fromH two one first last connector bridge whole upperQ aLow aHigh aPhase qBelow eLow hBelow
    omega
  refine ⟨connector,bridge,whole,aLow,aHigh,aPhase,qBelow,hBelow,eLow,ePhase,?_,?_⟩
  · intro admit
    have bad : A%9 = 2 := admit.2.2.2
    rw [aPhase] at bad
    omega
  · intro admit
    have bad : E < 8*N := admit.2.1
    clear large range belowH ceiling phase fromN fromH two one first last connector book bridge whole upperQ aLow aHigh aPhase qBelow hBelow ePhase admit
    omega

/-- The preselected two-dose check closes one physical bank with a
strict B8 rank at the same original N. -/
theorem two_twos_one_reenters {N H Q A C R j S B : Nat}
    (range : 8*N ≤ Q) (belowH : Q < H) (ceiling : H < 9*N)
    (fromN : Segment N H j S B) (fromH : Segment H Q 5 8 485)
    (two₁ : Segment Q A 1 2 1) (two₂ : Segment A C 1 2 1)
    (one : Segment C R 1 1 1) :
    Segment Q R 3 5 37 ∧ Segment H R 8 13 22567 ∧
    Segment N R (j+8) (S+13) (3^8*B+2^S*22567) ∧
    R < Q ∧ Front4bB8Debt.Admitted N R ∧ R-N < Q-N := by
  have first : 4*A = 3*Q+1 := two₁.book
  have second : 4*C = 3*A+1 := two₂.book
  have last : 2*R = 3*C+1 := one.book
  have twoBank : Segment Q C 2 4 7 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose two₁ two₂)
  have connector : Segment Q R 3 5 37 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose twoBank one)
  have book : 32*R = 27*Q+37 := connector.book
  have bridge : Segment H R 8 13 22567 := by
    simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] using
      (compose fromH connector)
  have whole : Segment N R (j+8) (S+13) (3^8*B+2^S*22567) :=
    compose fromN bridge
  have upperQ : Q < 9*N := by omega
  have below : R < Q := by omega
  have above : N ≤ R := by omega
  have under : R < 8*N := by omega
  have odd : R%2 = 1 := by
    rw [←A2Header.physical_endpoint one.physical]
    exact step_odd _
  have residue : R%9 = 2 := by omega
  exact ⟨connector,bridge,whole,below,⟨above,under,odd,residue⟩,
    Nat.sub_lt_sub_right above below⟩

end CollatzCharacterBridge.F1C7Labels
