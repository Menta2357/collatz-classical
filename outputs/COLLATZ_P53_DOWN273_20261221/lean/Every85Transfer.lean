import Every85Valuation
import Every1107Transfer
namespace Every85Transfer
open CollatzCharacterBridge.CoberturaInverted
open Phase85Physical (a W)
theorem transfer (m : Nat) (hm : 8≤m) :
    ∃ Q H, ∀ z, let q := Q+2^H*z
      (∃ s, s%2=1 ∧ W q=2^m*s) ∧ Transfer (a q) := by
  obtain ⟨Q,H,hh⟩ := Every85Valuation.every m hm
  refine ⟨Q,H,?_⟩
  intro z
  let q := Q+2^H*z
  obtain ⟨guard,hit⟩ := hh z
  change (∃ s, s%2=1 ∧ W q=2^m*s) ∧ Transfer (a q)
  refine ⟨guard,?_⟩
  unfold Transfer
  intro hx
  change GapSelector.run (20+H) (X (a q))=GapSelector.run (20+H) (Y (a q)) at hit
  rw [Every1107Transfer.same_orbit,Every1107Transfer.same_orbit] at hit
  have hc := (converges_shift (X (a q)) (20+H)).mpr hx
  rw [hit] at hc
  exact (converges_shift (Y (a q)) (20+H)).mp hc

#print axioms transfer
end Every85Transfer
