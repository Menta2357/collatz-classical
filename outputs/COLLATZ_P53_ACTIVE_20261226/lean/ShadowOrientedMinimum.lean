import ShadowChargeOriented15
import CompressionDelta
namespace ShadowOrientedMinimum
open TerrasClock P53Balance CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

def Bad (a : Nat) (rev : Bool) : Prop :=
  if rev then Converges (Y a) ∧ ¬Converges (X a)
  else Converges (X a) ∧ ¬Converges (Y a)

def value (a : Nat) (rev : Bool) : Nat := if rev then X a else Y a

def Minimal (a : Nat) (rev : Bool) : Prop :=
  Bad a rev ∧ ∀ b r, Bad b r → value a rev≤value b r

theorem hasMinimum (a : Nat) (r : Bool) (bad : Bad a r) :
    ∃ b s, Minimal b s := by
  classical
  have H (n : Nat) : ∀ x q, value x q=n → Bad x q → ∃ b s, Minimal b s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x q eq hx
      by_cases lower : ∃ b s, Bad b s ∧ value b s<n
      · obtain ⟨b,s,hb,lt⟩ := lower
        exact ih (value b s) lt b s rfl hb
      · refine ⟨x,q,hx,?_⟩
        intro b s hb
        apply Classical.byContradiction
        intro ht
        exact lower ⟨b,s,hb,by omega⟩
  exact H (value a r) a r rfl bad

/-- Under oriented minimum, ordinary P(j) is paid by the bad-arm value,
    independently of the size of the known arm. No change of Range523. -/
theorem payForward {a r} (h : Minimal a r) {j : Nat} (lt : Y j<value a r) :
    Transfer j := by
  classical
  intro hx
  apply Classical.byContradiction
  intro bad
  have B : Bad j false := ⟨hx,bad⟩
  have v := h.2 j false B
  change value a r≤Y j at v
  omega

theorem payReverse {a r} (h : Minimal a r) {j : Nat} (lt : X j<value a r) :
    Converges (Y j) → Converges (X j) := by
  classical
  intro hy
  apply Classical.byContradiction
  intro bad
  have B : Bad j true := ⟨hy,bad⟩
  have v := h.2 j true B
  change value a r≤X j at v
  omega

/-- The newly verified corridor rules out a forward minimum there,
    despite increased frozen index rank. -/
theorem exclude15 (t : Nat) : ¬Minimal (ShadowChargeOriented15.root.at t) false := by
  intro h
  have H : Converges (X (ShadowChargeOriented15.root.at t)) ∧
      ¬ Converges (Y (ShadowChargeOriented15.root.at t)) := h.1
  obtain ⟨hy,nx,lt⟩ := ShadowChargeOriented15.oriented t H.1 H.2
  have P : Bad (ShadowChargeOriented15.leaf.at t) true := ⟨hy,nx⟩
  have v := h.2 _ true P
  change Y (ShadowChargeOriented15.root.at t)≤X (ShadowChargeOriented15.leaf.at t) at v
  omega

theorem allTransfers (exclude : ∀ a r, ¬Minimal a r) :
    ∀ a, Transfer a := by
  classical
  intro a hx
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,s,h⟩ := hasMinimum a false (show Bad a false from ⟨hx,bad⟩)
  exact exclude b s h

/-- A new conditional proof contract, separate from the active residual:
    excluding every oriented minimum would imply the existing universal
    convergence theorem. Does not assert any such coverage. -/
theorem sufficient (exclude : ∀ a r, ¬Minimal a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply CompressionDelta.convergence_iff_remaining.mpr
  intro i _ _
  exact allTransfers exclude i
end ShadowOrientedMinimum
