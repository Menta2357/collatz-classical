import ShadowOrientedPositiveAtlasEquivV2
namespace ShadowOrientedWeightedExternalPathV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual ShadowOrientedChecker
open ShadowOrientedExternalChecker (stepOK pathOK)
set_option maxHeartbeats 1500000

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem stepSound {budget p : Prog} {a : Nat} {rev bad : Bool} {e : Edge} (ok : stepOK budget bad p e=true)
    (t : Nat) (min : WMin a rev) (B0 : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (h : State p bad t) : State e.dst bad t := by
  obtain ⟨op,q⟩ := e
  cases op with
  | forward => exact stateEquiv (eqConv ok t) h
  | backward => exact stateEquiv (eqConv ok t).symm h
  | lift j =>
    simp only [ShadowOrientedExternalChecker.stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [xp_at] at A
    rw [yp_at] at B
    have L := lessSound ok.2 t
    cases bad with
    | false =>
      simp only [Bool.false_eq_true,if_false,yp_at] at L
      have U := upper (j.at t) false
      change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) false<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      exact B.mpr (payF min P (A.mp h))
    | true =>
      simp only [if_true,xp_at] at L
      have U := upper (j.at t) true
      change ShadowOrientedPrice43NarrowDual.score (j.at t) true≤4*X (j.at t) at U
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) true<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      intro c
      exact h (A.mpr (payR min P (B.mp c)))
  | drop j =>
    simp only [ShadowOrientedExternalChecker.stepOK,Bool.and_eq_true] at ok
    have A := eqConv ok.1.1 t
    have B := eqConv ok.1.2 t
    rw [yp_at] at A
    rw [xp_at] at B
    have L := lessSound ok.2 t
    cases bad with
    | false =>
      simp only [Bool.false_eq_true,if_false,xp_at] at L
      have U := upper (j.at t) true
      change ShadowOrientedPrice43NarrowDual.score (j.at t) true≤4*X (j.at t) at U
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) true<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      exact B.mpr (payR min P (A.mp h))
    | true =>
      simp only [if_true,yp_at] at L
      have U := upper (j.at t) false
      change ShadowOrientedPrice43NarrowDual.score (j.at t) false≤4*Y (j.at t) at U
      have P : ShadowOrientedPrice43NarrowDual.score (j.at t) false<ShadowOrientedPrice43NarrowDual.score a rev := by omega
      intro c
      exact h (A.mpr (payF min P (B.mp c)))

theorem pathSound {budget start terminal : Prog} {a : Nat} {rev bad : Bool} {es : List Edge}
    (ok : pathOK budget bad start terminal es=true) (t : Nat)
    (min : WMin a rev) (B0 : 4*budget.at t≤ShadowOrientedPrice43NarrowDual.score a rev) (h : State start bad t) : State terminal bad t := by
  induction es generalizing start with
  | nil => exact stateEquiv (eqConv ok t) h
  | cons e es ih =>
    simp only [ShadowOrientedExternalChecker.pathOK,Bool.and_eq_true] at ok
    exact ih ok.2 (stepSound ok.1 t min B0 h)

end ShadowOrientedWeightedExternalPathV2
