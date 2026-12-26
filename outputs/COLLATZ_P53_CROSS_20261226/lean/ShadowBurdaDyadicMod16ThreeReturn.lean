import ShadowBurdaDyadicMod3NetFamilies
namespace ShadowBurdaDyadicMod16ThreeReturn
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 5000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem paid (w : Nat) :
    Converges (3*(3203166+4194304*w)+1) ↔ Converges (81*(3203166+4194304*w)+20) := by
  have E := eqConv ⟨9609499,12582912⟩ ⟨259456466,339738624⟩ 22 22 (by decide +kernel) w
  change Converges (9609499+12582912*w) ↔ Converges (259456466+339738624*w) at E
  rw [show 3*(3203166+4194304*w)+1=9609499+12582912*w by omega,
      show 81*(3203166+4194304*w)+20=259456466+339738624*w by omega]
  exact E
theorem terminal (h b v w : Nat) (E : 3^h*b=16*v+3) (F : v=3203166+4194304*w) :
    Converges (2+2*(4^h*b)) ↔ Converges (1+2*(4^h*b)) := by
  have H := ShadowBurdaAdjacentEvenV2.normalize h b
  have L := eqConv ⟨2,2⟩ ⟨1,1⟩ 1 0 (by decide +kernel) (4^h*b)
  have R := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h*b)
  dsimp only [Prog.at] at L R
  rw [Nat.one_mul] at L
  have A := eqConv ⟨4,16⟩ ⟨1,3⟩ 4 0 (by decide +kernel) v
  have B := eqConv ⟨11,48⟩ ⟨20,81⟩ 4 0 (by decide +kernel) v
  have A' : Converges (1+3^h*b) ↔ Converges (3*v+1) := by
    rw [E,show 1+(16*v+3)=4+16*v by omega,show 3*v+1=1+3*v by omega]
    exact A
  have B' : Converges (2+3*(3^h*b)) ↔ Converges (81*v+20) := by
    rw [E,show 2+3*(16*v+3)=11+48*v by omega,show 81*v+20=20+81*v by omega]
    exact B
  have Q : Converges (3*v+1) ↔ Converges (81*v+20) := by rw [F]; exact paid w
  exact L.trans (H.1.trans (A'.trans (Q.trans (B'.symm.trans (H.2.symm.trans R.symm)))))
theorem transfer (r : Row) (rm : r∈entries) (t h b v w : Nat)
    (E : r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)))
    (F : 3^h*b=16*v+3) (pay : v=3203166+4194304*w) : Transfer (r.e.root.at t) := by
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
    ((terminal h b v w F pay).trans (scale r.sep (1+2*(4^h*b))).symm)
  exact fun hx => R.mpr (P.mp (L.mp hx))
end ShadowBurdaDyadicMod16ThreeReturn
