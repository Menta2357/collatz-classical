import Entrada545875ExactFallback
import Entrada545875Exact
import Entrada545875ExactFallbackScreen
namespace Entrada545875ExactFallback
open CollatzCharacterBridge.CoberturaInverted
def widened (n : Nat) : Bool :=
  decide (¬(n%27%3=0 ∨ n%27=26) ∨ (n%3=0 ∧ ¬((n/3)%27%3=1 ∨ (n/3)%27=20)))
theorem coveredRows : ((List.range 81).filter widened).length = 68 := by decide +kernel
theorem finishWidened (n : Nat) (ok : widened n=true)
    (ih : Salida545875.Restricted (18373266658387+53496602689536*n)) :
    Transfer (18373266658387+53496602689536*n) := by
  unfold widened at ok
  have on := of_decide_eq_true ok
  rcases on with g|⟨div,g⟩
  · exact Entrada545875Exact.finishExact n g ih
  · have eq : n=3*(n/3) := by omega
    have e : 18373266658387+53496602689536*n =
        18373266658387+160489808068608*(n/3) := by omega
    rw [e] at ih ⊢
    exact finishFallback (n/3) g ih
#print axioms finishWidened
#print axioms coveredRows
#print axioms finishFallback
end Entrada545875ExactFallback
