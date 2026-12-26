import ShadowOrientedPrice43
namespace ShadowOrientedPrice43Selective
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000
/-- Restricted auxiliary order: weight 4 only for high forward roots.
This is separate from Range523. -/
def score (a : Nat) (r : Bool) : Nat :=
  if r then 3*X a else if (9*a+7)%2048=0 then 4*Y a else 3*Y a
def WMin (a : Nat) (r : Bool) : Prop :=
  Bad a r ∧ ∀ b s, Bad b s → score a r≤score b s

theorem le43 (a : Nat) (r : Bool) : score a r≤ShadowOrientedPrice43.score a r := by
  cases r
  · unfold score ShadowOrientedPrice43.score
    simp only [Bool.false_eq_true,if_false]
    split <;> omega
  · exact Nat.le_refl _

theorem transfer43 {a r} (h : WMin a r) (equal : score a r=ShadowOrientedPrice43.score a r) :
    ShadowOrientedPrice43.WMin a r := by
  refine ⟨h.1,?_⟩
  intro b s B
  exact Nat.le_trans (equal ▸ h.2 b s B) (le43 b s)

theorem excludePhase3 {a n c : Nat} (hc : 0<c)
    (high : 3*X a+1=2^(n+11)*c)
    (phase : (3^(n+6)*c)%4=3) : ¬WMin a false := by
  intro LM
  have E : 9*a+7=2048*(2^n*c) := by
    unfold X at high
    rw [show n+11=11+n by omega,Nat.pow_add,show (2:Nat)^11=2048 by decide,Nat.mul_assoc] at high
    omega
  have mod : (9*a+7)%2048=0 := by rw [E]; simp
  have eq : score a false=ShadowOrientedPrice43.score a false := by simp [score,ShadowOrientedPrice43.score,mod]
  exact ShadowOrientedPrice43.excludePhase3 hc high phase (transfer43 LM eq)

theorem hasMinimum (a : Nat) (r : Bool) (bad : Bad a r) : ∃ b s, WMin b s := by
  classical
  have H (n : Nat) : ∀ x q, score x q=n → Bad x q → ∃ b s, WMin b s := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x q eq hx
      by_cases lower : ∃ b s, Bad b s ∧ score b s<n
      · obtain ⟨b,s,hb,lt⟩ := lower
        exact ih (score b s) lt b s rfl hb
      · refine ⟨x,q,hx,?_⟩
        intro b s hb
        apply Classical.byContradiction
        intro ht
        exact lower ⟨b,s,hb,by omega⟩
  exact H (score a r) a r rfl bad

theorem payF {a r} (h : WMin a r) {j : Nat} (lt : score j false<score a r) : Transfer j := by
  classical
  intro hx
  apply Classical.byContradiction
  intro bad
  have v := h.2 j false (show Bad j false from ⟨hx,bad⟩)
  omega
theorem payR {a r} (h : WMin a r) {j : Nat} (lt : score j true<score a r) :
    Converges (Y j) → Converges (X j) := by
  classical
  intro hy
  apply Classical.byContradiction
  intro bad
  have v := h.2 j true (show Bad j true from ⟨hy,bad⟩)
  omega

theorem sufficient (exclude : ∀ a r, ¬WMin a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply CompressionDelta.convergence_iff_remaining.mpr
  intro i _ _ hx
  classical
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,s,h⟩ := hasMinimum i false (show Bad i false from ⟨hx,bad⟩)
  exact exclude b s h
end ShadowOrientedPrice43Selective
