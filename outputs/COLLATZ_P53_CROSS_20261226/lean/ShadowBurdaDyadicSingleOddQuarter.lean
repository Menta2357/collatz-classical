import ShadowBurdaDyadicQuadOddNegativeFamilies
namespace ShadowBurdaDyadicSingleOddQuarter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pair (h b : Nat) (r : ShadowBurdaGroup1Minus1.PairRow) (rm : r∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (E : 3^h*b=r.root.at s) :
    Converges (8*(4^h*b)+8) ↔ Converges (8*(4^h*b)+5) := by
  have H := ShadowBurdaAdjacentEvenV2.normalize h b
  have L := eqConv ⟨8,8⟩ ⟨1,1⟩ 3 0 (by decide +kernel) (4^h*b)
  have R := eqConv ⟨5,8⟩ ⟨2,3⟩ 3 0 (by decide +kernel) (4^h*b)
  dsimp only [Prog.at] at L R
  rw [Nat.one_mul] at L
  have P := ShadowBurdaGroup1Minus1.pairEq r (List.mem_filter.mp rm).1 s
  rw [←E,show 3^h*b+1=1+3^h*b by omega,show 3*(3^h*b)+2=2+3*(3^h*b) by omega] at P
  rw [show 8*(4^h*b)+8=8+8*(4^h*b) by omega, show 8*(4^h*b)+5=5+8*(4^h*b) by omega]
  exact L.trans (H.1.trans (P.trans (H.2.symm.trans R.symm)))
theorem transfer (r : Row) (rm : r∈entries) (n j u h b : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1)
    (F : 3*u+1=2^(r.sep-j)*(8*(4^h*b)+5))
    (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (G : 3^h*b=f.root.at s) : Transfer (r.e.root.at n) := by
  apply ShadowBurdaDyadicSingleOddEvenEnd.transfer r rm n j u (8*(4^h*b)+5) hj E odd F
  rw [show 8*(4^h*b)+5+3=8*(4^h*b)+8 by omega]
  exact (pair h b f fm s G).mp
end ShadowBurdaDyadicSingleOddQuarter
