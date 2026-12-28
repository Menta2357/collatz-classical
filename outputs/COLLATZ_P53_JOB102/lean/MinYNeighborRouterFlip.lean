import MinYNeighborRouter
namespace MinYNeighborRouterFlip
open MinYWeight1075 MinYNeighborTransition MinYNeighborRouter MinYNeighborSignedReturn

def Both (C : Nat → Prop) (a : State) : Prop :=
  Obl C a ∧ Obl (fun n=>¬C n) a

theorem flip (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (q : Nat) (Q : q%2=1) :
    Neighbor C (8*q) ↔ (C (9*((3*q+1)/2)-1) → C ((3*q+1)/2)) := by
  have L : F (8*q+1)=12*q+2 := by unfold F; rw [if_neg (by omega)]; omega
  have A : F (12*q+2)=6*q+1 := by unfold F; rw [if_pos (by omega)]; omega
  have B : F (6*q+1)=9*q+2 := by unfold F; rw [if_neg (by omega)]; omega
  have P : F (8*q)=4*q := by unfold F; rw [if_pos (by omega)]; omega
  have D : F (4*q)=2*q := by unfold F; rw [if_pos (by omega)]; omega
  have E : F (2*q)=q := by unfold F; rw [if_pos (by omega)]; omega
  have G : F q=(3*q+1)/2 := by unfold F; rw [if_neg (by omega)]
  have H : F (9*q+2)=9*((3*q+1)/2)-1 := by unfold F; rw [if_neg (by omega)]; omega
  unfold Neighbor
  rw [←I (8*q+1),L,←I (12*q+2),A,←I (6*q+1),B,←I (8*q),P,←I (4*q),D,←I (2*q),E,←I (9*q+2),H,←I q,G]

theorem flipBoth (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (q : Nat) (Q : q%2=1) :
    Both C (.neighbor (8*q)) ↔ Both C (.signed ((3*q+1)/2)) := by
  classical
  unfold Both
  simp only [Obl]
  rw [flip C I q Q,flip (fun n=>¬C n) (fun n=>not_congr (I n)) q Q]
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

def next2 (a : State) : Option State :=
  match next a with
  | some b => some b
  | none => match a with
    | .neighbor n => if n%16=8 then some (.signed ((3*(n/8)+1)/2)) else none
    | .signed _ => none

theorem next2Down (a b : State) (G : next2 a=some b) : pot b<pot a := by
  cases a with
  | signed q =>
    unfold next2 at G
    split at G
    next v H =>
      simp at G; subst b
      exact nextDown _ _ H
    next => contradiction
  | neighbor n =>
    unfold next2 at G
    split at G
    next v H =>
      simp at G; subst b
      exact nextDown _ _ H
    next H =>
      change (if n%16=8 then some (.signed ((3*(n/8)+1)/2)) else none)=some b at G
      split at G
      next L =>
        simp at G; subst b
        simp only [pot,potS,potN]
        omega
      next => contradiction

theorem next2Sound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (a b : State)
    (G : next2 a=some b) : Both C a ↔ Both C b := by
  cases a with
  | signed q =>
    unfold next2 at G
    split at G
    next v H =>
      simp at G; subst b
      unfold Both
      rw [nextSound C I _ _ H,nextSound (fun n=>¬C n) (fun n=>not_congr (I n)) _ _ H]
    next => contradiction
  | neighbor n =>
    unfold next2 at G
    split at G
    next v H =>
      simp at G; subst b
      unfold Both
      rw [nextSound C I _ _ H,nextSound (fun n=>¬C n) (fun n=>not_congr (I n)) _ _ H]
    next H =>
      change (if n%16=8 then some (.signed ((3*(n/8)+1)/2)) else none)=some b at G
      split at G
      next L =>
        simp at G; subst b
        have E : n=8*(n/8) := by omega
        have P : (n/8)%2=1 := by omega
        conv => lhs; rw [E]
        exact flipBoth C I (n/8) P
      next => contradiction

inductive Route2 : State → Prop where
  | done {a : State} : Good a → Route2 a
  | step {a b : State} : next2 a=some b → Route2 b → Route2 a

theorem routeSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {a : State} (P : Route2 a) : Both C a := by
  induction P with
  | done G =>
    exact ⟨goodSound C I _ G,goodSound (fun n=>¬C n) (fun n=>not_congr (I n)) _ G⟩
  | step E _ ih => exact (next2Sound C I _ _ E).mpr ih
end MinYNeighborRouterFlip
