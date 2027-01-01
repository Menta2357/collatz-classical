import MinYNeighborRouterFlip
namespace MinYNeighborRouterReverse
open MinYWeight1075 MinYNeighborTransition MinYNeighborReverseRun MinYNeighborRouter
open MinYNeighborRouterFlip MinYNeighborSignedReturn

theorem reverseToSigned (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) (K : k%2=1) :
    Reverse C (4*k) ↔ (C (9*((3*k+1)/2)-1) → C ((3*k+1)/2)) := by
  have A : F (3*(4*k)+2)=6*k+1 := by unfold F; rw [if_pos (by omega)]; omega
  have B : F (6*k+1)=9*k+2 := by unfold F; rw [if_neg (by omega)]; omega
  have D : F (9*k+2)=9*((3*k+1)/2)-1 := by unfold F; rw [if_neg (by omega)]; omega
  have E : F (4*k)=2*k := by unfold F; rw [if_pos (by omega)]; omega
  have G : F (2*k)=k := by unfold F; rw [if_pos (by omega)]; omega
  have H : F k=(3*k+1)/2 := by unfold F; rw [if_neg (by omega)]
  unfold Reverse
  rw [←I (3*(4*k)+2),A,←I (6*k+1),B,←I (9*k+2),D,
    ←I (4*k),E,←I (2*k),G,←I k,H]

theorem passage (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n)
    (k r u l : Nat) (U : 0<u) (M : 3*k+3=2^r*u)
    (E : 3^r*u-1=4*l) (O : l%2=1) :
    Neighbor C (4*k+2) ↔ (C (9*((3*l+1)/2)-1) → C ((3*l+1)/2)) := by
  have H := MinYNeighborReverseRun.neighborStep C I k
  have A : 3*k+2=2^r*u-1 := by omega
  rw [A] at H
  exact H.trans ((reverseHeight C I r u U).trans (by rw [E]; exact reverseToSigned C I l O))

theorem passageBoth (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n)
    (k r u l : Nat) (U : 0<u) (M : 3*k+3=2^r*u)
    (E : 3^r*u-1=4*l) (O : l%2=1) :
    Both C (.neighbor (4*k+2)) ↔ Both C (.signed ((3*l+1)/2)) := by
  classical
  unfold Both
  simp only [Obl]
  rw [passage C I k r u l U M E O,passage (fun n=>¬C n) (fun n=>not_congr (I n)) k r u l U M E O]
  unfold Signed
  constructor
  · intro ⟨A,B⟩
    constructor
    · intro P; apply Classical.byContradiction; intro N; exact B N P
    · intro P H; exact P (A H)
  · intro ⟨A,B⟩
    constructor
    · intro P; apply Classical.byContradiction; intro N; exact B N P
    · intro P H; exact P (A H)

inductive Edge : State → State → Prop where
  | old {a b : State} : next2 a=some b → Edge a b
  | rev (k r u l : Nat) : 0<u → 3*k+3=2^r*u → 3^r*u-1=4*l → l%2=1 →
      pot (.signed ((3*l+1)/2))<pot (.neighbor (4*k+2)) →
      Edge (.neighbor (4*k+2)) (.signed ((3*l+1)/2))
theorem edgeDown {a b : State} (H : Edge a b) : pot b<pot a := by
  cases H with
  | old E => exact next2Down _ _ E
  | rev k r u l U M E O D => exact D
theorem edgeSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {a b : State}
    (H : Edge a b) : Both C a ↔ Both C b := by
  cases H with
  | old E => exact next2Sound C I _ _ E
  | rev k r u l U M E O D => exact passageBoth C I k r u l U M E O

inductive Route3 : State → Prop where
  | done {a : State} : Good a → Route3 a
  | step {a b : State} : Edge a b → Route3 b → Route3 a
theorem routeSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {a : State} (P : Route3 a) : Both C a := by
  induction P with
  | done G => exact ⟨goodSound C I _ G,goodSound (fun n=>¬C n) (fun n=>not_congr (I n)) _ G⟩
  | step E _ ih => exact (edgeSound C I E).mpr ih
end MinYNeighborRouterReverse
