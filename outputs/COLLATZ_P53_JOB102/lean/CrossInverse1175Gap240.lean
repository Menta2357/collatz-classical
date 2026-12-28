import CrossInverse1175RefinedDiag
namespace CrossInverse1175Gap240
open CrossInverse1175RefinedV3 TerrasClock Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def row : Row := ⟨240,65536,⟨20572491844578111,5615859363936731136⟩,⟨10286245922289055,2807929681968365568⟩,29,28,16,15⟩
#eval (decide (LeafOK row.phase row.period row.l),decide (LeafOK row.phase row.period row.r),decide (Good row))
theorem pay (w : Nat) (get : Rest28Triple.Get ((root row.phase row.period).at w)) : Transfer ((root row.phase row.period).at w) :=
  CrossInverse1175RefinedV3.pay row (by decide +kernel) w get
end CrossInverse1175Gap240
