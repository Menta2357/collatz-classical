import MinYNeighborRouterReverse
namespace MinYNeighborRouterPlus
open MinYWeight1075 MinYNeighborTransition MinYNeighborRouter MinYNeighborSignedReturn
open MinYNeighborRouterFlip MinYNeighborRouterReverse

theorem toThree (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) (K : k%2=1) :
    Neighbor C (16*k) ↔ (C (3*((3*k+1)/2)-1) → C ((3*k+1)/2)) := by
  have A : F (16*k+1)=24*k+2 := by unfold F; rw [if_neg (by omega)]; omega
  have B : F (24*k+2)=12*k+1 := by unfold F; rw [if_pos (by omega)]; omega
  have D : F (12*k+1)=18*k+2 := by unfold F; rw [if_neg (by omega)]; omega
  have E : F (18*k+2)=9*k+1 := by unfold F; rw [if_pos (by omega)]; omega
  have H : F (9*k+1)=3*((3*k+1)/2)-1 := by unfold F; rw [if_pos (by omega)]; omega
  have P : F (16*k)=8*k := by unfold F; rw [if_pos (by omega)]; omega
  have Q : F (8*k)=4*k := by unfold F; rw [if_pos (by omega)]; omega
  have R : F (4*k)=2*k := by unfold F; rw [if_pos (by omega)]; omega
  have S : F (2*k)=k := by unfold F; rw [if_pos (by omega)]; omega
  have T : F k=(3*k+1)/2 := by unfold F; rw [if_neg (by omega)]
  unfold Neighbor
  rw [←I (16*k+1),A,←I (24*k+2),B,←I (12*k+1),D,←I (18*k+2),E,←I (9*k+1),H,
      ←I (16*k),P,←I (8*k),Q,←I (4*k),R,←I (2*k),S,←I k,T]

theorem toThreeBoth (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k : Nat) (K : k%2=1) :
    Both C (.neighbor (16*k)) ↔
      (Signed3 C ((3*k+1)/2) ∧ Signed3 (fun n=>¬C n) ((3*k+1)/2)) := by
  classical
  unfold Both
  simp only [Obl]
  rw [toThree C I k K,toThree (fun n=>¬C n) (fun n=>not_congr (I n)) k K]
  unfold Signed3
  constructor
  · intro ⟨A,B⟩
    constructor
    · intro P; apply Classical.byContradiction; intro N; exact B N P
    · intro P H; exact P (A H)
  · intro ⟨A,B⟩
    constructor
    · intro P; apply Classical.byContradiction; intro N; exact B N P
    · intro P H; exact P (A H)

theorem plusN (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k s : Nat)
    (K : k%2=1) (E : (3*k+1)/2=2*s+1) :
    Both C (.neighbor (16*k)) ↔ Both C (.neighbor (3*s+1)) := by
  rw [toThreeBoth C I k K,E,signed3Odd C I s,signed3Odd (fun n=>¬C n) (fun n=>not_congr (I n)) s]
  rfl
theorem plusS (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (k s : Nat)
    (K : k%2=1) (E : (3*k+1)/2=2*s) (S : 0<s) :
    Both C (.neighbor (16*k)) ↔ Both C (.signed s) := by
  rw [toThreeBoth C I k K,E,signed3Even C I s S,signed3Even (fun n=>¬C n) (fun n=>not_congr (I n)) s S]
  rfl
inductive Edge4 : State → State → Prop where
  | old {a b : State} : Edge a b → Edge4 a b
  | pn (k s : Nat) : k%2=1 → (3*k+1)/2=2*s+1 → Edge4 (.neighbor (16*k)) (.neighbor (3*s+1))
  | ps (k s : Nat) : k%2=1 → (3*k+1)/2=2*s → 0<s → Edge4 (.neighbor (16*k)) (.signed s)
theorem edgeDown {a b : State} (P : Edge4 a b) : pot b<pot a := by
  cases P with
  | old E => exact MinYNeighborRouterReverse.edgeDown E
  | pn k s K E => simp only [pot,potN]; omega
  | ps k s K E S => simp only [pot,potN,potS]; omega
theorem edgeSound (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {a b : State}
    (P : Edge4 a b) : Both C a ↔ Both C b := by
  cases P with
  | old E => exact MinYNeighborRouterReverse.edgeSound C I E
  | pn k s K E => exact plusN C I k s K E
  | ps k s K E S => exact plusS C I k s K E S
end MinYNeighborRouterPlus
