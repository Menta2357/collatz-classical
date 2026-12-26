import ShadowOrientedRegionEntryV2
namespace ShadowOrientedNarrowExternalPathV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedRegionEntryV2 (price priceAt)
set_option maxHeartbeats 1500000


def strictPrice (j : Prog) (dir : Bool) : Prog :=
  if j.d%8192=0 ∧ j.d%3=0 then price j dir
  else ⟨4*(badArm j dir).a,4*(badArm j dir).d⟩

theorem upperPrice (j : Prog) (dir : Bool) (t : Nat) :
    ShadowOrientedPrice43NarrowDual.score (j.at t) dir≤(strictPrice j dir).at t := by
  by_cases H : j.d%8192=0 ∧ j.d%3=0
  · rw [strictPrice,if_pos H,priceAt j dir t H.1 H.2]
    exact Nat.le_refl _
  · rw [strictPrice,if_neg H]
    have U:=upper (j.at t) dir
    have V:=badValue j dir t
    rw [←V] at U
    change _≤4*((badArm j dir).a+(badArm j dir).d*t) at U
    change _≤4*(badArm j dir).a+(4*(badArm j dir).d)*t
    rw [Nat.mul_add,←Nat.mul_assoc] at U
    exact U

def stepOK (budget : Prog) (bad : Bool) (p : Prog) (e : Edge) : Bool :=
  match e.op with
  | .forward => Phase85Unweighted.meet p 1 e.dst 0
  | .backward => Phase85Unweighted.meet e.dst 1 p 0
  | .lift j => Phase85Unweighted.meet p 0 (xp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (yp j) 0 && less (strictPrice j bad) budget
  | .drop j => Phase85Unweighted.meet p 0 (yp j) 0 &&
      Phase85Unweighted.meet e.dst 0 (xp j) 0 && less (strictPrice j (!bad)) budget

def pathOK (budget : Prog) (bad : Bool) (start terminal : Prog) : List Edge → Bool
  | [] => Phase85Unweighted.meet start 0 terminal 0
  | e::es => stepOK budget bad start e && pathOK budget bad e.dst terminal es

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem stepSound {budget p : Prog} {a : Nat} {rev bad : Bool} {e : Edge} (ok : stepOK budget bad p e=true)
    (t : Nat) (min : WMin a rev) (B0 : budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (h : State p bad t) : State e.dst bad t := by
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
    cases bad with
    | false =>
      have U := upperPrice j false t
      change (strictPrice j false).at t<budget.at t at L
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) false<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      exact B.mpr (payF min P (A.mp h))
    | true =>
      have U := upperPrice j true t
      change (strictPrice j true).at t<budget.at t at L
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) true<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      intro c
      exact h (A.mpr (payR min P (B.mp c)))
  | drop j =>
    simp only [stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    have L := lessSound ok.2 t
    cases bad with
    | false =>
      have U := upperPrice j true t
      change (strictPrice j true).at t<budget.at t at L
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) true<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      exact B.mpr (payR min P (A.mp h))
    | true =>
      have U := upperPrice j false t
      change (strictPrice j false).at t<budget.at t at L
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) false<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      intro c
      exact h (A.mpr (payF min P (B.mp c)))

theorem pathSound {budget start terminal : Prog} {a : Nat} {rev bad : Bool} {es : List Edge}
    (ok : pathOK budget bad start terminal es=true) (t : Nat)
    (min : WMin a rev) (B0 : budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t min B0 h)

end ShadowOrientedNarrowExternalPathV2
