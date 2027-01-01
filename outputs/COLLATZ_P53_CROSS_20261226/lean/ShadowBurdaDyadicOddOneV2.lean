import ShadowBurdaDyadicOddFamilies
namespace ShadowBurdaDyadicOddOneV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pair (v h c : Nat) (ent : 6+9*v=2^h*c)
    (odd : c%2=1) (ph : (3^h*c)%4=3) :
    Converges (19+32*v) ↔ Converges (17+32*v) := by
  have L := eqConv ⟨19,32⟩ ⟨11,18⟩ 4 0 (by decide +kernel) v
  have R := eqConv ⟨17,32⟩ ⟨10,18⟩ 4 0 (by decide +kernel) v
  dsimp only [Prog.at] at L R
  have E : (5+9*v)+1=2^h*c := by omega
  have A := ShadowBurdaAdjacentAdaptiveV3.adjacent (5+9*v) h c E odd ph
  rw [show 2*(5+9*v)=10+18*v by omega,show 10+18*v+1=11+18*v by omega] at A
  exact L.trans (A.symm.trans R.symm)
theorem transfer (r : Row) (rm : r∈entries) (n v h c : Nat)
    (E : r.e.base.at n+1=2^(r.sep-1)*(17+32*v))
    (ent : 6+9*v=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3) :
    Transfer (r.e.root.at n) := by
  have H := List.all_eq_true.mp entryOK r rm
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨ve,ed⟩,sc⟩ := H
  have sw := (of_decide_eq_true ed).1
  have hk := (of_decide_eq_true ed).2.2.2.1
  simp only [validEntry,sw,Bool.false_eq_true,if_false,Bool.and_eq_true] at ve
  have L := eqConv (xp r.e.root) (small (shape r.sep) r.e.base) 11 0 ve.1 n
  have R := eqConv (yp r.e.root) (large (shape r.sep) r.e.base) 11 0 ve.2 n
  rw [xp_at,smallAt] at L
  rw [yp_at,largeAt] at R
  change Converges (X (r.e.root.at n)) ↔ Converges (r.e.base.at n+(2^r.sep+1)) at L
  change Converges (Y (r.e.root.at n)) ↔ Converges (1*r.e.base.at n+1) at R
  have pow : (2:Nat)^r.sep=2^(r.sep-1)*2 := by rw [←Nat.pow_succ]; congr 1; omega
  have EL : r.e.base.at n+(2^r.sep+1)=2^(r.sep-1)*(19+32*v) := by
    rw [show r.e.base.at n+(2^r.sep+1)=(r.e.base.at n+1)+2^r.sep by omega,E,pow,
      ←Nat.mul_add,show 17+32*v+2=19+32*v by omega]
  rw [EL] at L
  rw [Nat.one_mul,E] at R
  have P := (scale (r.sep-1) (19+32*v)).trans
    ((pair v h c ent odd ph).trans (scale (r.sep-1) (17+32*v)).symm)
  exact fun hx => R.mpr (P.mp (L.mp hx))
end ShadowBurdaDyadicOddOneV2
