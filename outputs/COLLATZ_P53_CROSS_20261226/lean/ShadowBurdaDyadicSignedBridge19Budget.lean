import ShadowBurdaDyadicSignedBridge19TransportV2
namespace ShadowBurdaDyadicSignedBridge19Budget
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 1000000
theorem rowsBound : entries.all (fun r => decide (r.e.base.a≤10*r.e.root.a ∧ r.e.base.d≤10*r.e.root.d))=true := by decide +kernel
theorem amplify (m b d : Nat) (E : 16*(2^m*d)≤3^(2*m)*b) :
    16*(3^m*d)≤4^(2*m)*b := by
  have H : 16*(2^m*d)≤9^m*b := by simpa only [Nat.pow_mul] using E
  have Q : 27^m≤32^m := Nat.pow_le_pow_left (by decide : 27≤32) m
  have L : 9^m*(16*(3^m*d))≤9^m*(16^m*b) := by
    calc
      _=16*(27^m*d) := by
        rw [show (27:Nat)=9*3 by decide,Nat.mul_pow]; ac_rfl
      _≤16*(32^m*d) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right d Q)
      _=16^m*(16*(2^m*d)) := by
        rw [show (32:Nat)=16*2 by decide,Nat.mul_pow]; ac_rfl
      _≤16^m*(9^m*b) := Nat.mul_le_mul_left _ H
      _=_ := by ac_rfl
  have B := Nat.le_of_mul_le_mul_left L (Nat.pow_pos (by decide : 0<(9:Nat)))
  simpa only [Nat.pow_mul] using B
theorem budget (r : Row) (rm : r∈entries) (t n k d b v : Nat) (N : n=6 ∨ n=7) (D : 0<d)
    (G : r.e.base.at t+1=2^r.sep*(1+2*(4^(2*(19+k))*b)))
    (U : 3^(2*(19+k))*b+1=2^(n-1)*c (19+k) d)
    (E : 3^(12+k)*d=36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27) :
    4096*(2*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+1)<729*(2*r.e.root.at t+1) := by
  have dd : 2^2≤2^(19+k) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  have pd := Nat.mul_le_mul_right d dd
  have LL : 16*(2^(19+k)*d)≤3^(2*(19+k))*b := by
    unfold c at U
    rcases N with rfl|rfl
    · change 4*d≤2^(19+k)*d at pd
      change 3^(2*(19+k))*b+1=32*(2^(19+k)*d-1) at U
      omega
    · change 4*d≤2^(19+k)*d at pd
      change 3^(2*(19+k))*b+1=64*(2^(19+k)*d-1) at U
      omega
  have M := amplify (19+k) b d LL
  have H := of_decide_eq_true (List.all_eq_true.mp rowsBound r rm)
  have B : r.e.base.at t≤10*r.e.root.at t := by
    unfold Prog.at
    have Q := Nat.mul_le_mul_right t H.2
    rw [Nat.mul_assoc] at Q
    omega
  have S : 1≤r.sep := by
    have H := List.all_eq_true.mp entryOK r rm
    simp only [Bool.and_eq_true] at H
    exact (of_decide_eq_true H.1.2).2.2.2.1
  have Z := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) S
  have Z' := Nat.mul_le_mul_right (1+2*(4^(2*(19+k))*b)) Z
  change 2*(1+2*(4^(2*(19+k))*b))≤2^r.sep*(1+2*(4^(2*(19+k))*b)) at Z'
  have Q : 3^(19+k)*d=2187*(36*ShadowBurdaDyadicSignedBridge19UniversalLeaf.leaf.at v+27) := by
    rw [show 19+k=7+(12+k) by omega,Nat.pow_add,Nat.mul_assoc,E]
  omega
end ShadowBurdaDyadicSignedBridge19Budget
