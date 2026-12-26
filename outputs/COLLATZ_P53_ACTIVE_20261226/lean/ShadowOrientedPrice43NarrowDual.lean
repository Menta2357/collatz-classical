import ShadowOrientedDualDeepForwardV2
namespace ShadowOrientedPrice43NarrowDual
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000
/-- Auxiliary order discounts only two atlas-complement cells.
Forward 8191 with a%3≠0 and reverse 5460∧2mod3. -/
def score (a : Nat) (r : Bool) : Nat :=
  if r then if a%8192=5460 ∧ a%3=2 then 3*X a else 4*X a
  else if a%8192=8191 ∧ a%3≠0 then 3*Y a else 4*Y a
def WMin (a : Nat) (r : Bool) : Prop :=
  Bad a r ∧ ∀ b s, Bad b s → score a r≤score b s

theorem upper (a : Nat) (r : Bool) : score a r≤4*value a r := by
  cases r
  · unfold score value; simp only [Bool.false_eq_true,if_false]; split <;> omega
  · unfold score value; simp only [if_true]; split <;> omega

theorem leDiscount (a : Nat) (r : Bool) : score a r≤ShadowOrientedPrice43Discount.score a r := by
  cases r
  · unfold score ShadowOrientedPrice43Discount.score; simp only [Bool.false_eq_true,if_false]; split <;> omega
  · exact Nat.le_refl _

theorem transferDiscount {a r} (LM : WMin a r) (same : score a r=ShadowOrientedPrice43Discount.score a r) :
    ShadowOrientedPrice43Discount.WMin a r := by
  refine ⟨LM.1,?_⟩
  intro b s B
  exact Nat.le_trans (same ▸ LM.2 b s B) (leDiscount b s)

theorem highForwardScore {a n c : Nat} (high : 3*X a+1=2^(n+11)*c) :
    score a false=4*Y a := by
  have H : (9*a+7)%2048=0 := by
    have E : 9*a+7=2^(n+11)*c := by unfold X at high; omega
    rw [show n+11=11+n by omega,Nat.pow_add,show (2:Nat)^11=2048 by decide,Nat.mul_assoc] at E
    rw [E]; simp
  have guard : a%8192≠8191 := by omega
  simp [score,guard]

theorem excludePhase3 {a n c : Nat} (hc : 0<c)
    (high : 3*X a+1=2^(n+11)*c)
    (phase : (3^(n+6)*c)%4=3) : ¬WMin a false := by
  intro h
  exact ShadowOrientedPrice43Discount.excludePhase3 hc high phase
    (transferDiscount h (highForwardScore high))

theorem physical {a r} (LM : WMin a r) (same : score a r=4*value a r) : Minimal a r := by
  refine ⟨LM.1,?_⟩
  intro b s B
  have H:=Nat.le_trans (LM.2 b s B) (upper b s)
  rw [same] at H; omega

theorem noForwardDiscountedCell :
    ShadowOrientedPrice43DiscountAtlasV2.atlasCovered 8191 false=false := by decide +kernel

theorem retain {a r} (h : ShadowOrientedPrice43DiscountAtlasV2.atlasCovered a r=true) : ¬WMin a r := by
  have P:=ShadowOrientedPrice43DiscountAtlasV2.physicalAtlas h
  intro LM
  apply P
  apply physical LM
  cases r
  · have guard : a%8192≠8191 := by
      intro E
      have H:=ShadowOrientedPrice43DiscountAtlasV2.periodic a false
      rw [E,noForwardDiscountedCell,h] at H
      contradiction
    simp [score,value,guard]
  · have guard : a%8192≠5460 := by
      intro E
      have H:=ShadowOrientedPrice43DiscountAtlasV2.periodic a true
      rw [E,ShadowOrientedPrice43DiscountAtlasV2.noDiscountedCell,h] at H
      contradiction
    simp [score,value,guard]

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
end ShadowOrientedPrice43NarrowDual
