import P53Holdout37
import P53Calls345

namespace Holdout37
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase1_27_31 (Prior)

def Target (i : Nat) := i%2048=33 ∨ i%2048=37
def Exterior : Prop :=
  ∀ j, P53Weighted.Need j → ¬(Prior j ∨ P53Local322.Target j) → ¬Target j → Transfer j

theorem phase37 (i : Nat) (p : i%2048=37) (need : P53Weighted.Need i)
    (ih : P53Local345.IH i) : Transfer i := by
  rcases liveSplit p need with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact P53Local345.branch37 _ (by omega) ih
  · exact holdout t (fun j ok n33 n37 down => ih j ⟨ok,n33,n37⟩ down)

theorem fromExterior (ext : Exterior) (i : Nat) (t : Target i) (need : P53Weighted.Need i) :
    Transfer i := by
  have ih : P53Local345.IH i := by
    intro j ok _
    obtain ⟨hj,cut,_⟩ := P53Local345.admissible ok
    exact ext j hj cut (fun h => h.elim ok.2.1 ok.2.2)
  exact t.elim (fun h => P53Local345.phase33 i h ih) (fun h => phase37 i h need ih)

end Holdout37
