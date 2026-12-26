import ShadowBurdaDyadicSingleOddQuarter
namespace ShadowBurdaDyadicOddReturn
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem normalize (h b : Nat) :
    (Converges (2+4^h*b) ↔ Converges (2+3^h*b)) ∧
    (Converges (2+3*(4^h*b)) ↔ Converges (2+3*(3^h*b))) := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    have H := ih (3*b)
    have L := eqConv ⟨2,4⟩ ⟨2,3⟩ 2 0 (by decide +kernel) (4^h*b)
    have R := eqConv ⟨2,12⟩ ⟨2,9⟩ 2 0 (by decide +kernel) (4^h*b)
    dsimp only [Prog.at] at L R
    rw [show 4*(4^h*b)=4^(h+1)*b by rw [Nat.pow_succ]; ac_rfl,
        show 3*(4^h*b)=4^h*(3*b) by ac_rfl] at L
    rw [show 12*(4^h*b)=3*(4^(h+1)*b) by
          calc
            12*(4^h*b)=(3*4)*(4^h*b) := rfl
            _=3*(4^(h+1)*b) := by rw [Nat.pow_succ]; ac_rfl,
        show 9*(4^h*b)=3*(4^h*(3*b)) by
          calc
            9*(4^h*b)=(3*3)*(4^h*b) := rfl
            _=3*(4^h*(3*b)) := by ac_rfl] at R
    rw [show 3^h*(3*b)=3^(h+1)*b by rw [Nat.pow_succ,Nat.mul_assoc]] at H
    exact ⟨L.trans H.1,R.trans H.2⟩
theorem pair (h b : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 3^h*b=f.root.at s) :
    Converges (2*(4^h*b)+4) ↔ Converges (2*(4^h*b)+1) := by
  have H := normalize h b
  have L := eqConv ⟨4,2⟩ ⟨2,1⟩ 1 0 (by decide +kernel) (4^h*b)
  have R := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h*b)
  dsimp only [Prog.at] at L R
  rw [Nat.one_mul] at L
  have P := pairEq ShadowBurdaDyadicOddPort.bank.shape f (ShadowBurdaDyadicOddPort.pairValid f fm) s
  change Converges (f.root.at s+2) ↔ Converges (3*f.root.at s+2) at P
  rw [←F,show 3^h*b+2=2+3^h*b by omega,show 3*(3^h*b)+2=2+3*(3^h*b) by omega] at P
  rw [show 2*(4^h*b)+4=4+2*(4^h*b) by omega,show 2*(4^h*b)+1=1+2*(4^h*b) by omega]
  exact L.trans (H.1.trans (P.trans (H.2.symm.trans R.symm)))
theorem transfer (r : Row) (rm : r∈entries) (n j u h b : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1)
    (F : 3*u+1=2^(r.sep-j)*(2*(4^h*b)+1))
    (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (G : 3^h*b=f.root.at s) : Transfer (r.e.root.at n) := by
  apply ShadowBurdaDyadicSingleOddEvenEnd.transfer r rm n j u (2*(4^h*b)+1) hj E odd F
  rw [show 2*(4^h*b)+1+3=2*(4^h*b)+4 by omega]
  exact (pair h b f fm s G).mp
end ShadowBurdaDyadicOddReturn
