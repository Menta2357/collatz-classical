import ShadowBurdaDyadicSignedBridge19Budget
namespace ShadowBurdaDyadicSignedBridge19AdaptivePayV3
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 1000000
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)
theorem pay (r : Row) (rm : r∈entries) (t n k d b v : Nat) (N : n=6 ∨ n=7) (D : 0<d)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^(2*(19+k))*b)))
    (U : 3^(2*(19+k))*b+1=2^(n-1)*c (19+k) d)
    (E : 3^(12+k)*d=36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27)
    (get : Rest28Triple.Get (r.e.root.at t)) : Transfer (r.e.root.at t) := by
  have price := ShadowBurdaDyadicSignedBridge19Budget.budget r rm t n k d b v N D G U E
  have P := ShadowBurdaDyadicSignedBridge19UniversalLeaf.paid _ v price get
  let h:=2*(19+k)
  let u:=3^h*b
  have pay := ShadowBurdaDyadicSignedBridge19TransportV2.terminal n k d v u N D U E P
  have norm := ShadowBurdaAdjacentEvenV2.normalize h b
  have L0 := eqConv ⟨2,2⟩ ⟨1,1⟩ 1 0 (by decide +kernel) (4^h*b)
  have R0 := eqConv ⟨1,2⟩ ⟨2,3⟩ 1 0 (by decide +kernel) (4^h*b)
  simp only [Prog.at,Nat.one_mul] at L0 R0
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
    change r.e.base.at t+1=2^r.sep*(1+2*(4^h*b)) at G
    rw [show r.e.base.at t+(2^r.sep+1)=(r.e.base.at t+1)+2^r.sep by omega,G,
      show 2+2*(4^h*b)=(1+2*(4^h*b))+1 by omega,Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_add,Nat.mul_one]
  rw [EL] at L
  rw [Nat.one_mul,G] at R
  have LL := L.trans ((scale r.sep _).trans (L0.trans norm.1))
  have RR := R.trans ((scale r.sep _).trans (R0.trans norm.2))
  change Converges (X (r.e.root.at t)) ↔ Converges (1+u) at LL
  change Converges (Y (r.e.root.at t)) ↔ Converges (2+3*u) at RR
  rw [Nat.add_comm 1 u] at LL
  rw [Nat.add_comm 2 (3*u)] at RR
  exact fun hx=>RR.mpr (pay (LL.mp hx))
end ShadowBurdaDyadicSignedBridge19AdaptivePayV3
