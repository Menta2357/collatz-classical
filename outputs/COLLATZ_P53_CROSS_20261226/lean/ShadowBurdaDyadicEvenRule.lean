import ShadowBurdaDyadicAdjacentFamilies
namespace ShadowBurdaDyadicEvenRule
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem transfer (r : Row) (rm : r∈entries) (t h b : Nat)
    (E : r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)))
    (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (F : 3^h*b=f.root.at s) : Transfer (r.e.root.at t) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 t
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 t
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at t)) ↔ Converges (r.e.base.at t+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at t)) ↔ Converges (1*r.e.base.at t+1) at R
  have EL : r.e.base.at t+(2^r.sep+1)=2^r.sep*(2+2*(4^h*b)) := by
    rw [show r.e.base.at t+(2^r.sep+1)=(r.e.base.at t+1)+2^r.sep by omega,E,
      show 2+2*(4^h*b)= (1+2*(4^h*b))+1 by omega]
    simp only [Nat.mul_add,Nat.mul_one]
  rw [EL] at L
  rw [Nat.one_mul,E] at R
  have P := (scale r.sep (2+2*(4^h*b))).trans
    ((ShadowBurdaAdjacentEvenV2.terminal h b f fm s F).trans (scale r.sep (1+2*(4^h*b))).symm)
  exact fun hx => R.mpr (P.mp (L.mp hx))
end ShadowBurdaDyadicEvenRule
