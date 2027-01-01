import Every1107Valuation
import P53FlexAffine
namespace Every1107Transfer
open CollatzCharacterBridge.CoberturaInverted
open Phase1107Physical (a W)
private theorem same_step (x : Nat) : GapSelector.F x=TerrasClock.shortcut x := by
  unfold GapSelector.F TerrasClock.shortcut
  by_cases h : x%2=0
  · rw [if_pos h, if_neg (by omega : x%2≠1)]
  · rw [if_neg h, if_pos (by omega : x%2=1)]
theorem same_orbit (k x : Nat) : GapSelector.run k x=TerrasClock.orbit x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [GapSelector.run_add k 1,TerrasClock.orbit_succ,← ih]
    exact same_step _

theorem transfer (m : Nat) (hm : 5≤m) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^m*s) ∧ Transfer (a q) := by
  obtain ⟨Q,H,hh⟩ := Every1107Valuation.forValuation m hm
  refine ⟨Q,H,?_⟩
  intro z
  let q := Q+2^H*z
  obtain ⟨guard,hit⟩ := hh z
  change (∃ s, s%2=1 ∧ W q=2^m*s) ∧ Transfer (a q)
  refine ⟨guard,?_⟩
  unfold Transfer
  intro hx
  change GapSelector.run (14+H) (X (a q))=GapSelector.run (14+H) (Y (a q)) at hit
  rw [same_orbit,same_orbit] at hit
  have hc := (converges_shift (X (a q)) (14+H)).mpr hx
  rw [hit] at hc
  exact (converges_shift (Y (a q)) (14+H)).mp hc

#print axioms transfer
end Every1107Transfer
