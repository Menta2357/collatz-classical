import ShadowBurdaDyadicSignedBridge19AdaptiveChoiceV2
namespace ShadowBurdaDyadicSignedBridge19LeafCRTV8
open Phase85Unweighted ShadowBurdaDyadicSignedBridge19UniversalLeaf
set_option maxHeartbeats 1000000
private theorem linear (s : Nat) : 4*(522803+524288*s)+3=2091215+2097152*s := by
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega
private theorem inverse (s : Nat) (B : (4*(522803+524288*s)+3)%59049=0) :
    s%59049=37991 := by
  rw [linear,Nat.add_mod,Nat.mul_mod,show 2091215%59049=24500 by decide,show 2097152%59049=30437 by decide] at B
  have B1 : (24500+(30437*s)%59049)%59049=0 := by
    rw [Nat.mul_mod 30437 s]
    change (24500+30437*(s%59049)%59049)%59049=0
    exact B
  have B2 : (30437*s)%59049=34549 := by
    clear B
    have P := Nat.mod_lt (30437*s) (by decide : 0<59049)
    omega
  have B3 : (34847*(30437*s))%59049=37991 := by
    rw [Nat.mul_mod 34847 (30437*s),B2]
  rw [←Nat.mul_assoc] at B3
  change (1060638139*s)%59049=37991 at B3
  rw [Nat.mul_mod,show 1060638139%59049=1 by decide,Nat.one_mul,Nat.mod_mod] at B3
  exact B3
private theorem decode (z : Nat) (F : (3*z)%2097152=2079341) (D : z%59049=0) :
    ∃ v : Nat, 9*z=36*leaf.at v+27 := by
  obtain ⟨t,E⟩ : ∃ t,2079341+2097152*t=3*z := by
    refine ⟨(3*z)/2097152,?_⟩
    have Q := Nat.mod_add_div (3*z) 2097152
    rw [F] at Q
    exact Q
  have W : t%3=2 := by
    have Q := congrArg (fun x : Nat=>x%3) E
    change (2079341+2097152*t)%3=(3*z)%3 at Q
    rw [Nat.add_mod,Nat.mul_mod] at Q
    have R : (3*z)%3=0 := Nat.mul_mod_right _ _
    rw [R] at Q
    change (2+2*(t%3)%3)%3=0 at Q
    clear F D E
    have lt := Nat.mod_lt t (by decide : 0<3)
    omega
  obtain ⟨s,T⟩ : ∃ s,t=2+3*s := by
    refine ⟨t/3,?_⟩
    have Q := Nat.mod_add_div t 3
    rw [W] at Q
    exact Q.symm
  have J : z=4*(522803+524288*s)+3 := by
    clear F D W
    omega
  have B : (4*(522803+524288*s)+3)%59049=0 := by rw [←J]; exact D
  have C := inverse s B
  obtain ⟨v,S⟩ : ∃ v,s=37991+59049*v := by
    refine ⟨s/59049,?_⟩
    have Q := Nat.mod_add_div s 59049
    rw [C] at Q
    exact Q.symm
  refine ⟨v,?_⟩
  simp only [leaf,Prog.at]
  clear F D B C W
  omega
theorem leafOf (k d : Nat) (F : (3^(11+k)*d)%2097152=2079341) :
    ∃ v : Nat, 3^(12+k)*d=36*leaf.at v+27 := by
  have D : (3^(10+k)*d)%59049=0 := by
    rw [Nat.pow_add,Nat.mul_assoc]
    change (59049*(3^k*d))%59049=0
    exact Nat.mul_mod_right _ _
  have E : 3^(11+k)*d=3*(3^(10+k)*d) := by
    rw [show 11+k=1+(10+k) by omega,Nat.pow_add,Nat.mul_assoc]
  have K : 3^(12+k)*d=9*(3^(10+k)*d) := by
    rw [show 12+k=2+(10+k) by omega,Nat.pow_add,Nat.mul_assoc]
  rw [E] at F
  rw [K]
  exact decode _ F D
end ShadowBurdaDyadicSignedBridge19LeafCRTV8
