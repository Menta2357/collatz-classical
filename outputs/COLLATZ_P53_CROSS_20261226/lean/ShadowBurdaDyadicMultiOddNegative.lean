import ShadowBurdaDyadicMultiOddFamiliesV2
namespace ShadowBurdaDyadicMultiOddNegative
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pair (t : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 9*t+3=f.root.at s) : Converges (64*t+34) ↔ Converges (64*t+25) := by
  have L := eqConv ⟨34,64⟩ ⟨5,9⟩ 6 0 (by decide +kernel) t
  have R := eqConv ⟨25,64⟩ ⟨11,27⟩ 6 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  have H := pairEq ShadowBurdaDyadicOddPort.bank.shape f (ShadowBurdaDyadicOddPort.pairValid f fm) s
  change Converges (f.root.at s+2) ↔ Converges (3*f.root.at s+2) at H
  rw [←F,show 9*t+3+2=5+9*t by omega,show 3*(9*t+3)+2=11+27*t by omega] at H
  rw [show 64*t+34=34+64*t by omega,show 64*t+25=25+64*t by omega]
  exact L.trans (H.trans R.symm)
end ShadowBurdaDyadicMultiOddNegative
