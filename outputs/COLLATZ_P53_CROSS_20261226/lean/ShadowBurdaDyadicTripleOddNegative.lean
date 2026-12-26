import ShadowBurdaDyadicTripleOddFamilies
namespace ShadowBurdaDyadicTripleOddNegative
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
    (s : Nat) (F : 3*t+2=f.root.at s) : Converges (64*t+80) ↔ Converges (64*t+53) := by
  have L := eqConv ⟨80,64⟩ ⟨8,6⟩ 5 0 (by decide +kernel) t
  have R := eqConv ⟨53,64⟩ ⟨5,6⟩ 5 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  have B := ShadowBurdaDyadicSingleOdd.bankPort (3*t+2) f fm s F
  rw [show 2*(3*t+2)+4=8+6*t by omega,show 2*(3*t+2)+1=5+6*t by omega] at B
  rw [show 64*t+80=80+64*t by omega,show 64*t+53=53+64*t by omega]
  exact L.trans (B.trans R.symm)
end ShadowBurdaDyadicTripleOddNegative
