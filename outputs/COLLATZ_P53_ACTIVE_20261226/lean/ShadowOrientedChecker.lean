import ShadowOrientedBroad45
namespace ShadowOrientedChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance ShadowOrientedMinimum
set_option maxHeartbeats 1500000

inductive Move where
  | forward
  | backward
  | lift (j : Prog)
  | drop (j : Prog)

structure Edge where
  op : Move
  dst : Prog

def badArm (p : Prog) (rev : Bool) : Prog := if rev then xp p else yp p
def goodArm (p : Prog) (rev : Bool) : Prog := if rev then yp p else xp p
def State (p : Prog) (bad : Bool) (t : Nat) : Prop :=
  if bad then ¬Converges (p.at t) else Converges (p.at t)

def less (p q : Prog) : Bool := decide (p.a<q.a ∧ p.d≤q.d)
theorem lessSound {p q : Prog} (h : less p q=true) (t : Nat) : p.at t<q.at t := by
  have H := of_decide_eq_true h
  exact Nat.add_lt_add_of_lt_of_le H.1 (Nat.mul_le_mul_right t H.2)

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem stateEquiv {p q : Prog} {bad : Bool} (h : Converges (p.at t) ↔ Converges (q.at t)) :
    State p bad t → State q bad t := by
  cases bad with
  | false => exact h.mp
  | true => exact fun b hq => b (h.mpr hq)

def stepOK (root : Prog) (rev bad : Bool) (p : Prog) (e : Edge) : Bool :=
  match e.op with
  | .forward => Phase85Unweighted.meet p 1 e.dst 0
  | .backward => Phase85Unweighted.meet e.dst 1 p 0
  | .lift j => Phase85Unweighted.meet p 0 (xp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (yp j) 0 &&
      less (if bad then xp j else yp j) (badArm root rev)
  | .drop j => Phase85Unweighted.meet p 0 (yp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (xp j) 0 &&
      less (if bad then yp j else xp j) (badArm root rev)

theorem badValue (root : Prog) (rev : Bool) (t : Nat) :
    (badArm root rev).at t=value (root.at t) rev := by
  cases rev <;> simp [badArm,value,xp_at,yp_at]

theorem stepSound {root p : Prog} {rev bad : Bool} {e : Edge} (ok : stepOK root rev bad p e=true)
    (t : Nat) (min : Minimal (root.at t) rev) (h : State p bad t) : State e.dst bad t := by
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
    rw [badValue] at L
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
    rw [badValue] at L
    cases bad with
    | false =>
      simp only [Bool.false_eq_true,if_false,xp_at] at L
      exact B.mpr (payReverse min L (A.mp h))
    | true =>
      simp only [if_true,yp_at] at L
      intro c
      exact h (A.mpr (payForward min L (B.mp c)))

def pathOK (root : Prog) (rev bad : Bool) (start terminal : Prog) : List Edge → Bool
  | [] => Phase85Unweighted.meet start 0 terminal 0
  | e::es => stepOK root rev bad start e && pathOK root rev bad e.dst terminal es

theorem pathSound {root start terminal : Prog} {rev bad : Bool} {es : List Edge}
    (ok : pathOK root rev bad start terminal es=true) (t : Nat)
    (min : Minimal (root.at t) rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t min h)

structure Cert where
  root : Prog
  rev : Bool
  endAt : Prog
  badPath : List Edge
  goodPath : List Edge

def valid (c : Cert) : Bool :=
  pathOK c.root c.rev true (badArm c.root c.rev) c.endAt c.badPath &&
  pathOK c.root c.rev false (goodArm c.root c.rev) c.endAt c.goodPath

theorem sound (c : Cert) (ok : valid c=true) (t : Nat) : ¬Minimal (c.root.at t) c.rev := by
  intro min
  have B : State (badArm c.root c.rev) true t := by
    have h := min.1
    cases e : c.rev <;> simp [Bad,e,badArm,State,xp_at,yp_at] at h ⊢ <;> exact h.2
  have G : State (goodArm c.root c.rev) false t := by
    have h := min.1
    cases e : c.rev <;> simp [Bad,e,goodArm,State,xp_at,yp_at] at h ⊢ <;> exact h.1
  simp only [valid,Bool.and_eq_true] at ok
  have bad := pathSound ok.1 t min B
  have good := pathSound ok.2 t min G
  exact bad good

end ShadowOrientedChecker
