import ShadowOrientedPrice43Selective
namespace ShadowOrientedPrice43SelectiveChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedChecker ShadowOrientedPrice43Selective
set_option maxHeartbeats 1500000

/-- Only admission prices are rechecked. The original physical certificate
must still pass its exact affine parity and meeting validator. -/
def edgePaid (root : Prog) (rev bad : Bool) (t : Nat) (e : Edge) : Bool :=
  match e.op with
  | .lift j => decide (score (j.at t) bad < score (root.at t) rev)
  | .drop j => decide (score (j.at t) (!bad) < score (root.at t) rev)
  | _ => true

def certPaid (c : Cert) (t : Nat) : Bool :=
  c.badPath.all (edgePaid c.root c.rev true t) &&
  c.goodPath.all (edgePaid c.root c.rev false t)

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem stepSound {root p : Prog} {rev bad : Bool} {e : Edge} (ok : stepOK root rev bad p e=true)
    (t : Nat) (paid : edgePaid root rev bad t e=true)
    (min : WMin (root.at t) rev) (h : State p bad t) : State e.dst bad t := by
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
    cases bad with
    | false =>
      simp only [edgePaid,Bool.not_false,Bool.not_true] at paid
      have L := of_decide_eq_true paid
      exact B.mpr (payF min L (A.mp h))
    | true =>
      simp only [edgePaid,Bool.not_false,Bool.not_true] at paid
      have L := of_decide_eq_true paid
      intro c
      exact h (A.mpr (payR min L (B.mp c)))
  | drop j =>
    simp only [stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    cases bad with
    | false =>
      simp only [edgePaid,Bool.not_false,Bool.not_true] at paid
      have L := of_decide_eq_true paid
      exact B.mpr (payR min L (A.mp h))
    | true =>
      simp only [edgePaid,Bool.not_false,Bool.not_true] at paid
      have L := of_decide_eq_true paid
      intro c
      exact h (A.mpr (payF min L (B.mp c)))

theorem pathSound {root start terminal : Prog} {rev bad : Bool} {es : List Edge}
    (ok : pathOK root rev bad start terminal es=true) (t : Nat)
    (paid : es.all (edgePaid root rev bad t)=true)
    (min : WMin (root.at t) rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    simp only [List.all_cons,Bool.and_eq_true] at paid
    exact ih ok.2 paid.2 (stepSound ok.1 t paid.1 min h)

theorem sound (c : Cert) (ok : valid c=true) (t : Nat) (paid : certPaid c t=true) : ¬WMin (c.root.at t) c.rev := by
  intro min
  have B : State (badArm c.root c.rev) true t := by
    have h := min.1
    cases e : c.rev <;> simp [Bad,e,badArm,State,xp_at,yp_at] at h ⊢ <;> exact h.2
  have G : State (goodArm c.root c.rev) false t := by
    have h := min.1
    cases e : c.rev <;> simp [Bad,e,goodArm,State,xp_at,yp_at] at h ⊢ <;> exact h.1
  simp only [valid,Bool.and_eq_true] at ok
  simp only [certPaid,Bool.and_eq_true] at paid
  have bad := pathSound ok.1 t paid.1 min B
  have good := pathSound ok.2 t paid.2 min G
  exact bad good

end ShadowOrientedPrice43SelectiveChecker
