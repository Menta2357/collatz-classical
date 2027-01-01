import ShadowBurdaDyadicQuadOddFamilies
namespace ShadowBurdaDyadicQuadOddNegative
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
    (s : Nat) (F : 9*t+8=f.root.at s) : Converges (512*t+564) ↔ Converges (512*t+483) := by
  have L := eqConv ⟨564,512⟩ ⟨20,18⟩ 8 0 (by decide +kernel) t
  have R := eqConv ⟨483,512⟩ ⟨17,18⟩ 8 0 (by decide +kernel) t
  dsimp only [Prog.at] at L R
  have B := ShadowBurdaDyadicSingleOdd.bankPort (9*t+8) f fm s F
  rw [show 2*(9*t+8)+4=20+18*t by omega,show 2*(9*t+8)+1=17+18*t by omega] at B
  rw [show 512*t+564=564+512*t by omega,show 512*t+483=483+512*t by omega]
  exact L.trans (B.trans R.symm)
end ShadowBurdaDyadicQuadOddNegative
