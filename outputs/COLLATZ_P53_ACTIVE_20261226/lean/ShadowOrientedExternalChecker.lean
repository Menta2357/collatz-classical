import ShadowOrientedPositiveNormalizeV2
namespace ShadowOrientedExternalChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedChecker
set_option maxHeartbeats 1500000

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

def stepOK (budget : Prog) (bad : Bool) (p : Prog) (e : Edge) : Bool :=
  match e.op with
  | .forward => Phase85Unweighted.meet p 1 e.dst 0
  | .backward => Phase85Unweighted.meet e.dst 1 p 0
  | .lift j => Phase85Unweighted.meet p 0 (xp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (yp j) 0 &&
      less (if bad then xp j else yp j) budget
  | .drop j => Phase85Unweighted.meet p 0 (yp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (xp j) 0 &&
      less (if bad then yp j else xp j) budget

theorem stepSound {budget p : Prog} {a : Nat} {rev bad : Bool} {e : Edge} (ok : stepOK budget bad p e=true)
    (t : Nat) (min : Minimal a rev) (B0 : budget.at t≤value a rev) (h : State p bad t) : State e.dst bad t := by
  obtain ⟨op,q⟩ := e
  cases op with
  | forward => exact stateEquiv (eqConv ok t) h
  | backward => exact stateEquiv (eqConv ok t).symm h
  | lift j =>
    simp only [stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [xp_at] at A
    rw [yp_at] at B
    have L := lessSound ok.2 t
    have L := Nat.lt_of_lt_of_le L B0
    cases bad with
    | false =>
      simp only [Bool.false_eq_true,if_false,yp_at] at L
      exact B.mpr (payForward min L (A.mp h))
    | true =>
      simp only [if_true,xp_at] at L
      intro c
      exact h (A.mpr (payReverse min L (B.mp c)))
  | drop j =>
    simp only [stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    have L := lessSound ok.2 t
    have L := Nat.lt_of_lt_of_le L B0
    cases bad with
    | false =>
      simp only [Bool.false_eq_true,if_false,xp_at] at L
      exact B.mpr (payReverse min L (A.mp h))
    | true =>
      simp only [if_true,yp_at] at L
      intro c
      exact h (A.mpr (payForward min L (B.mp c)))

def pathOK (budget : Prog) (bad : Bool) (start terminal : Prog) : List Edge → Bool
  | [] => Phase85Unweighted.meet start 0 terminal 0
  | e::es => stepOK budget bad start e && pathOK budget bad e.dst terminal es

theorem pathSound {budget start terminal : Prog} {a : Nat} {rev bad : Bool} {es : List Edge}
    (ok : pathOK budget bad start terminal es=true) (t : Nat)
    (min : Minimal a rev) (B0 : budget.at t≤value a rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t min B0 h)

structure Row where
  v : Prog
  terminal : Prog
  p : List Edge
  q : List Edge

def x (v : Prog) (phase : Bool) : Prog :=
  if phase then ⟨v.a+1,v.d⟩ else ⟨2*v.a+1,2*v.d⟩
def y (v : Prog) (phase : Bool) : Prog :=
  if phase then ⟨2*v.a+1,2*v.d⟩ else ⟨3*v.a+1,3*v.d⟩
def budget (v : Prog) (rev : Bool) : Prog :=
  if rev then ⟨5*v.a,5*v.d⟩ else ⟨34*v.a,34*v.d⟩

theorem xAt (v : Prog) (phase : Bool) (t : Nat) :
    (x v phase).at t=if phase then v.at t+1 else 2*v.at t+1 := by
  cases phase <;> simp [x,Prog.at,Nat.mul_add,Nat.mul_assoc] <;> omega
theorem yAt (v : Prog) (phase : Bool) (t : Nat) :
    (y v phase).at t=if phase then 2*v.at t+1 else 3*v.at t+1 := by
  cases phase <;> simp [y,Prog.at,Nat.mul_add,Nat.mul_assoc] <;> omega
theorem budgetAt (v : Prog) (rev : Bool) (t : Nat) :
    (budget v rev).at t=if rev then 5*v.at t else 34*v.at t := by
  cases rev <;> simp [budget,Prog.at,Nat.mul_add,Nat.mul_assoc]

def valid (phase rev : Bool) (c : Row) : Bool :=
  pathOK (budget c.v rev) rev (x c.v phase) c.terminal c.p &&
  pathOK (budget c.v rev) (!rev) (y c.v phase) c.terminal c.q

theorem sound (phase rev : Bool) (c : Row) (ok : valid phase rev c=true)
    {a : Nat} (t : Nat) (min : Minimal a rev)
    (bound : (budget c.v rev).at t≤value a rev)
    (HX : Converges (X a) ↔ Converges ((x c.v phase).at t))
    (HY : Converges (Y a) ↔ Converges ((y c.v phase).at t)) : False := by
  simp only [valid,Bool.and_eq_true] at ok
  cases rev
  · have H : State (x c.v phase) false t := HX.mp min.1.1
    have B : State (y c.v phase) true t := fun g => min.1.2 (HY.mpr g)
    have G := pathSound ok.1 t min bound H
    have K := pathSound ok.2 t min bound B
    exact K G
  · have H : State (x c.v phase) true t := fun g => min.1.2 (HX.mpr g)
    have B : State (y c.v phase) false t := HY.mp min.1.1
    have K := pathSound ok.1 t min bound H
    have G := pathSound ok.2 t min bound B
    exact K G
end ShadowOrientedExternalChecker
