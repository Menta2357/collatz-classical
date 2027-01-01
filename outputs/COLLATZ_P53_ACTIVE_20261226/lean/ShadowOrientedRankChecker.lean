import ShadowOrientedAtlas8192Count
namespace ShadowOrientedRankChecker
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedChecker
set_option maxHeartbeats 1500000

def price (root : Prog) (rev : Bool) (leaf : Prog) (rr : Bool) : Bool :=
  let v := AutoRank.high weights522 leaf.a leaf.d
  let w := AutoRank.low weights522 root.a root.d
  let L := ShadowOrientedRank.factor rr
  let R := ShadowOrientedRank.factor rev
  decide (L*(v*(2*leaf.a+1)) < R*(w*(2*root.a+1))) &&
  decide (L*(v*(2*leaf.d)) ≤ R*(w*(2*root.d)))

theorem priceSound {root leaf : Prog} {rev rr : Bool} (ok : price root rev leaf rr=true) (t : Nat) :
    ShadowOrientedRank.rank (leaf.at t) rr<ShadowOrientedRank.rank (root.at t) rev := by
  simp only [price,Bool.and_eq_true,decide_eq_true_eq] at ok
  let L := ShadowOrientedRank.factor rr
  let R := ShadowOrientedRank.factor rev
  change L*AutoRank.rank weights522 (leaf.a+leaf.d*t)<R*AutoRank.rank weights522 (root.a+root.d*t)
  unfold AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left L
    (Nat.mul_le_mul_right _ (AutoRank.upper weights522 leaf.a leaf.d t))) ?_
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left R
    (Nat.mul_le_mul_right _ (AutoRank.lower weights522 root.a root.d t)))
  have hs := Nat.mul_le_mul_right t ok.2
  change (L*(AutoRank.high weights522 leaf.a leaf.d*(2*leaf.d)))*t ≤
    (R*(AutoRank.low weights522 root.a root.d*(2*root.d)))*t at hs
  rw [Nat.mul_assoc L, Nat.mul_assoc R] at hs
  rw [AutoRank.expand,AutoRank.expand,Nat.mul_add L,Nat.mul_add R]
  exact Nat.add_lt_add_of_lt_of_le ok.1 hs

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

def stepOK (root : Prog) (rev bad : Bool) (p : Prog) (e : Edge) : Bool :=
  match e.op with
  | .forward => Phase85Unweighted.meet p 1 e.dst 0
  | .backward => Phase85Unweighted.meet e.dst 1 p 0
  | .lift j => Phase85Unweighted.meet p 0 (xp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (yp j) 0 && price root rev j bad
  | .drop j => Phase85Unweighted.meet p 0 (yp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (xp j) 0 && price root rev j (!bad)

theorem stepSound {root p : Prog} {rev bad : Bool} {e : Edge} (ok : stepOK root rev bad p e=true)
    (t : Nat) (min : ShadowOrientedRank.Minimum (root.at t) rev) (h : State p bad t) : State e.dst bad t := by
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
    have L := priceSound ok.2 t
    cases bad with
    | false => exact B.mpr (ShadowOrientedRank.payForward min L (A.mp h))
    | true => intro c; exact h (A.mpr (ShadowOrientedRank.payReverse min L (B.mp c)))
  | drop j =>
    simp only [stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    have L := priceSound ok.2 t
    cases bad with
    | false => exact B.mpr (ShadowOrientedRank.payReverse min L (A.mp h))
    | true => intro c; exact h (A.mpr (ShadowOrientedRank.payForward min L (B.mp c)))

def pathOK (root : Prog) (rev bad : Bool) (start terminal : Prog) : List Edge → Bool
  | [] => Phase85Unweighted.meet start 0 terminal 0
  | e::es => stepOK root rev bad start e && pathOK root rev bad e.dst terminal es

theorem pathSound {root start terminal : Prog} {rev bad : Bool} {es : List Edge}
    (ok : pathOK root rev bad start terminal es=true) (t : Nat)
    (min : ShadowOrientedRank.Minimum (root.at t) rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t min h)

def valid (c : Cert) : Bool :=
  pathOK c.root c.rev true (badArm c.root c.rev) c.endAt c.badPath &&
  pathOK c.root c.rev false (goodArm c.root c.rev) c.endAt c.goodPath

theorem sound (c : Cert) (ok : valid c=true) (t : Nat) : ¬ShadowOrientedRank.Minimum (c.root.at t) c.rev := by
  intro min
  have B : State (badArm c.root c.rev) true t := by
    have h := min.1
    cases e : c.rev <;> simp [ShadowOrientedMinimum.Bad,e,badArm,State,xp_at,yp_at] at h ⊢ <;> exact h.2
  have G : State (goodArm c.root c.rev) false t := by
    have h := min.1
    cases e : c.rev <;> simp [ShadowOrientedMinimum.Bad,e,goodArm,State,xp_at,yp_at] at h ⊢ <;> exact h.1
  simp only [valid,Bool.and_eq_true] at ok
  have bad := pathSound ok.1 t min B
  have good := pathSound ok.2 t min G
  exact bad good

end ShadowOrientedRankChecker
