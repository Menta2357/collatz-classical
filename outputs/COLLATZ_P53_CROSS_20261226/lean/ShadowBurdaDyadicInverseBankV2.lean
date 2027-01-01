import ShadowBurdaDyadicGapWordOrigin
namespace ShadowBurdaDyadicInverseBankV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pairEquiv (g : Shape) (e : Entry) (k : Nat) (ok : validEntry g e k=true)
    (t : Nat) (r : PairRow) (pr : valid g r=true) (s : Nat) (E : e.base.at t=r.root.at s) :
    Converges (X (e.root.at t)) ↔ Converges (Y (e.root.at t)) := by
  have P := pairEq g r pr s
  rw [←E] at P
  cases h : e.swap
  · simp only [validEntry,h,Bool.false_eq_true,if_false,Bool.and_eq_true] at ok
    have L := eqConv (xp e.root) (small g e.base) k 0 ok.1 t
    have R := eqConv (yp e.root) (large g e.base) k 0 ok.2 t
    rw [xp_at,smallAt] at L
    rw [yp_at,largeAt] at R
    exact L.trans (P.trans R.symm)
  · simp only [validEntry,h,if_true,Bool.and_eq_true] at ok
    have L := eqConv (xp e.root) (large g e.base) k 0 ok.1 t
    have R := eqConv (yp e.root) (small g e.base) k 0 ok.2 t
    rw [xp_at,largeAt] at L
    rw [yp_at,smallAt] at R
    exact L.trans (P.symm.trans R.symm)
theorem adjacent (p h c : Nat) (hh : 13≤h) (ent : p+1=2^h*c)
    (ph : (3^h*c)%4=1)
    (pay : Converges (X (ShadowBurdaAdjacentInverseWallV2.target h c)) ↔
      Converges (Y (ShadowBurdaAdjacentInverseWallV2.target h c))) :
    Converges (2*p) ↔ Converges (2*p+1) := by
  obtain ⟨A,B⟩ := ShadowBurdaAdjacentInverseWallV2.tail p h c hh ent ph
  have L := eqConv ⟨0,2⟩ ⟨0,1⟩ 1 0 (by decide +kernel) p
  have R := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) p
  have L' : Converges (2*p) ↔ Converges p := by simpa [Prog.at] using L
  have R' : Converges (2*p+1) ↔ Converges (3*p+2) := by simpa [Prog.at,Nat.add_comm] using R
  exact L'.trans (A.trans (pay.trans (B.symm.trans R'.symm)))
theorem transfer (r : Row) (rm : r∈entries) (t p h c : Nat)
    (E : r.e.base.at t+1=2^r.sep*(2*p)) (ent : p+1=2^h*c)
    (hh : 13≤h) (ph : (3^h*c)%4=1)
    (pay : Converges (X (ShadowBurdaAdjacentInverseWallV2.target h c)) ↔
      Converges (Y (ShadowBurdaAdjacentInverseWallV2.target h c))) : Transfer (r.e.root.at t) := by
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
  rw [show r.e.base.at t+(2^r.sep+1)=2^r.sep*(2*p+1) by rw [Nat.mul_add,Nat.mul_one]; omega] at L
  rw [Nat.one_mul,E] at R
  have Q := adjacent p h c hh ent ph pay
  exact fun hx => R.mpr ((scale r.sep (2*p)).mpr (Q.mpr ((scale r.sep (2*p+1)).mp (L.mp hx))))
end ShadowBurdaDyadicInverseBankV2
