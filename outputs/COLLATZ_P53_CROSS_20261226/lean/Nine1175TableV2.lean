import Nine1175Fast

namespace Nine1175Table
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def Phase (r : Nat) : Prop :=
  r ∈ [5,29,45,49,69,99,101,109,133,145,157,165,173,177,189,197,229,237]

theorem table (r : Nat) (hr : Phase r) :
    meet ⟨3*r+1,768⟩ 8 ⟨r+1,256⟩ 8 = true := by
  unfold Phase at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r <;> decide +kernel


end Nine1175Table
