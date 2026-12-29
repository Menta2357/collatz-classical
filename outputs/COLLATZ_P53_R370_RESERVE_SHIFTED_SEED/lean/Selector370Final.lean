import Selector370Coverage
open Pruned370 Selector370Data
namespace Selector370Final
def Test : Prop := ∀ s, Rem root s → Transfer (27*s)
theorem equivalent : Test ↔ ∀ n : Nat, 0<n → Conv n := by
 constructor
 · exact Selector370Coverage.reduced
 · intro h s _ _
   exact h _ (by omega)
#print axioms equivalent
end Selector370Final
