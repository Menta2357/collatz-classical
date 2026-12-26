import ShadowOrientedRegionEntryRows
namespace ShadowOrientedRegionLexMinimum
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

/-- Refine the same narrow minimum by its index, only at equal score.
The old minimum is a projection, so all earlier certificates remain valid. -/
def LMin (a : Nat) (rev : Bool) : Prop :=
  WMin a rev ∧ ∀ b s, Bad b s →
    ShadowOrientedPrice43NarrowDual.score b s=ShadowOrientedPrice43NarrowDual.score a rev → a≤b

def lower (a : Nat) (rev : Bool) (j : Nat) (dir : Bool) : Prop :=
  ShadowOrientedPrice43NarrowDual.score j dir<ShadowOrientedPrice43NarrowDual.score a rev ∨
    (ShadowOrientedPrice43NarrowDual.score j dir=ShadowOrientedPrice43NarrowDual.score a rev ∧ j<a)

theorem refineMinimum {a : Nat} {rev : Bool} (LM : WMin a rev) : ∃ b s, LMin b s := by
  classical
  have H (n : Nat) : ∀ t, WMin n t → ∃ b s, LMin b s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t M
      by_cases existsSmall : ∃ b s, WMin b s ∧ b<n
      · obtain ⟨b,s,B,L⟩:=existsSmall
        exact ih b L s B
      · refine ⟨n,t,M,?_⟩
        intro b s bad eq
        apply Classical.byContradiction
        intro h
        have W : WMin b s := ⟨bad, fun c q bc => eq.symm ▸ M.2 c q bc⟩
        exact existsSmall ⟨b,s,W,by omega⟩
  exact H a rev LM

theorem hasLexMinimum {a : Nat} {rev : Bool} (bad : Bad a rev) : ∃ b s, LMin b s := by
  obtain ⟨b,s,LM⟩:=ShadowOrientedPrice43NarrowDual.hasMinimum a rev bad
  exact refineMinimum LM

theorem noLowerBad {a j : Nat} {rev dir : Bool} (LM : LMin a rev) (h : lower a rev j dir) :
    ¬Bad j dir := by
  intro bad
  rcases h with lt|⟨eq,lt⟩
  · have H:=LM.1.2 j dir bad
    omega
  · have H:=LM.2 j dir bad eq
    omega

theorem payF {a j : Nat} {rev : Bool} (LM : LMin a rev) (h : lower a rev j false) : Transfer j := by
  intro hx
  apply Classical.byContradiction
  intro bad
  exact noLowerBad LM h ⟨hx,bad⟩

theorem payR {a j : Nat} {rev : Bool} (LM : LMin a rev) (h : lower a rev j true) :
    Converges (Y j) → Converges (X j) := by
  intro hy
  apply Classical.byContradiction
  intro bad
  exact noLowerBad LM h ⟨hy,bad⟩

theorem sufficient (exclude : ∀ a r, ¬LMin a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply ShadowOrientedPrice43NarrowDual.sufficient
  intro a r LM
  obtain ⟨b,s,M⟩:=refineMinimum LM
  exact exclude b s M
end ShadowOrientedRegionLexMinimum
