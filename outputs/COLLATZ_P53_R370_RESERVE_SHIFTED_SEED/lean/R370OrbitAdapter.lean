import Selector370Final
import CoberturaInverted
namespace R370OrbitAdapter
open CollatzCharacterBridge.CoberturaInverted
theorem orbit_eq (n k : Nat) : Pruned370.orbit n k = TerrasClock.orbit n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change Pruned370.orbit (Pruned370.step n) k = TerrasClock.orbit n (k+1)
    rw [ih]
    rw [show k+1=1+k by omega,TerrasClock.orbit_add]
    rfl
theorem conv_eq (n : Nat) : Pruned370.Conv n ↔ Converges n := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [← orbit_eq]; exact h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rwa [orbit_eq]⟩
theorem transfer_eq (i : Nat) : Pruned370.Transfer i ↔ Transfer i := by
  unfold Pruned370.Transfer Transfer X Y
  rw [conv_eq,conv_eq]
theorem equivalent : Selector370Final.Test ↔ (∀ n : Nat, 0<n → Converges n) := by
  rw [Selector370Final.equivalent]
  constructor
  · intro h n hn
    exact (conv_eq n).mp (h n hn)
  · intro h n hn
    exact (conv_eq n).mpr (h n hn)
#print axioms equivalent
end R370OrbitAdapter
