import ShadowOrientedRegionLexMinimum
namespace ShadowOrientedRegionLexEntry
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionLexMinimum
open ShadowOrientedRegionEntryV2 (price priceAt)
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

def periodic (p : Prog) : Bool := decide (p.d%8192=0 ∧ p.d%3=0)
def same (p q : Prog) : Bool := decide (p.a=q.a ∧ p.d=q.d)
def lowerOK (root : Prog) (rev : Bool) (j : Prog) (dir : Bool) : Bool :=
  periodic j &&
  (less (price j dir) (price root rev) ||
    (same (price j dir) (price root rev) && less j root))

theorem lowerSound {root j : Prog} {rev dir : Bool} (hr : periodic root=true)
    (ok : lowerOK root rev j dir=true) (t : Nat) :
    lower (root.at t) rev (j.at t) dir := by
  simp only [periodic,decide_eq_true_eq] at hr
  simp only [lowerOK,periodic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have P := priceAt root rev t hr.1 hr.2
  have Q := priceAt j dir t ok.1.1 ok.1.2
  rcases ok.2 with lt|⟨eq,idx⟩
  · have H := lessSound lt t
    rw [P,Q] at H
    exact .inl H
  · simp only [same,decide_eq_true_eq] at eq
    have H : (price j dir).at t=(price root rev).at t := by unfold Prog.at; rw [eq.1,eq.2]
    rw [P,Q] at H
    exact .inr ⟨H,lessSound idx t⟩

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

def stepOKLex (root : Prog) (rev : Bool) (p : Prog) (e : Edge) : Bool :=
  match e.op with
  | .forward => Phase85Unweighted.meet p 1 e.dst 0
  | .backward => Phase85Unweighted.meet e.dst 1 p 0
  | .lift j => Phase85Unweighted.meet p 0 (xp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (yp j) 0 && lowerOK root rev j true
  | .drop j => Phase85Unweighted.meet p 0 (yp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (xp j) 0 && lowerOK root rev j false

theorem stepSound {root p : Prog} {rev : Bool} {e : Edge}
    (hr : periodic root=true) (ok : stepOKLex root rev p e=true)
    (t : Nat) (min : LMin (root.at t) rev) (bad : ¬Converges (p.at t)) :
    ¬Converges (e.dst.at t) := by
  obtain ⟨op,q⟩ := e
  cases op with
  | forward => intro h; exact bad ((eqConv ok t).mpr h)
  | backward => intro h; exact bad ((eqConv ok t).mp h)
  | lift j =>
    simp only [stepOKLex,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [xp_at] at A
    rw [yp_at] at B
    intro h
    exact bad (A.mpr (ShadowOrientedRegionLexMinimum.payR min (lowerSound hr ok.2 t) (B.mp h)))
  | drop j =>
    simp only [stepOKLex,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    intro h
    exact bad (A.mpr (ShadowOrientedRegionLexMinimum.payF min (lowerSound hr ok.2 t) (B.mp h)))

def pathOKLex (root : Prog) (rev : Bool) (start terminal : Prog) : List Edge → Bool
  | [] => Phase85Unweighted.meet start 0 terminal 0
  | e::es => stepOKLex root rev start e && pathOKLex root rev e.dst terminal es

theorem pathSound {root start terminal : Prog} {rev : Bool} {es : List Edge}
    (hr : periodic root=true) (ok : pathOKLex root rev start terminal es=true)
    (t : Nat) (min : LMin (root.at t) rev) (bad : ¬Converges (start.at t)) :
    ¬Converges (terminal.at t) := by
  induction es generalizing start with
  | nil => intro h; exact bad ((eqConv ok t).mpr h)
  | cons e es ih =>
    simp only [pathOKLex,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound hr ok.1 t min bad)

structure Row where
  root : Prog
  rev : Bool
  terminal : Prog
  path : List Edge

def valid (s : Row) : Bool :=
  periodic s.root &&
  decide (0<s.terminal.a ∧ 68*(s.terminal.a+1)≤(price s.root s.rev).a ∧
    68*s.terminal.d≤(price s.root s.rev).d) &&
  pathOKLex s.root s.rev (badArm s.root s.rev) s.terminal s.path

theorem exclude (s : Row) (ok : valid s=true) (t : Nat) : ¬LMin (s.root.at t) s.rev := by
  intro LM
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hr:=ok.1.1
  have ⟨pos,p0,p1⟩:=ok.1.2
  have H := hr
  simp only [periodic,decide_eq_true_eq] at H
  have P := priceAt s.root s.rev t H.1 H.2
  have regionPrice : 68*(s.terminal.at t+1)≤ShadowOrientedPrice43NarrowDual.score (s.root.at t) s.rev := by
    rw [←P]
    have L := Nat.mul_le_mul_right t p1
    unfold Prog.at
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc]
    omega
  have termPos : 0<s.terminal.at t := by unfold Prog.at; omega
  have init : ¬Converges ((badArm s.root s.rev).at t) := by
    rw [badValue]
    have M := LM.1.1
    cases R : s.rev
    · simp [R,value] at *; exact M.2
    · simp [R,value] at *; exact M.2
  have bad := pathSound hr ok.2 t LM init
  exact bad (ShadowOrientedRegion68V2.region LM.1 termPos regionPrice)

end ShadowOrientedRegionLexEntry
