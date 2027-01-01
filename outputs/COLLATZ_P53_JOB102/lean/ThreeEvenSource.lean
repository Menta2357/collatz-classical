import AdaptiveLeft
namespace ThreeEvenSource
open AdaptiveOddRun
def J (a : Nat) :=256*a-3
theorem leftSource (a : Nat) (ha : 0<a) : TerrasClock.orbit (3*J a+2) 6=972*a-7 := by
  rw [←matchOrbit]
  have S : 3*J a+2=768*a-7 := by unfold J;omega
  rw [S]
  have E1 : F (768*a-7)=1152*a-10 := by unfold F;rw [if_pos (by omega)];omega
  have E2 : F (1152*a-10)=576*a-5 := by unfold F;rw [if_neg (by omega)];omega
  have E3 : F (576*a-5)=864*a-7 := by unfold F;rw [if_pos (by omega)];omega
  have E4 : F (864*a-7)=1296*a-10 := by unfold F;rw [if_pos (by omega)];omega
  have E5 : F (1296*a-10)=648*a-5 := by unfold F;rw [if_neg (by omega)];omega
  have E6 : F (648*a-5)=972*a-7 := by unfold F;rw [if_pos (by omega)];omega
  change F (F (F (F (F (F (768*a-7))))))=972*a-7
  rw [E1,E2,E3,E4,E5,E6]
theorem rightSource (a : Nat) (ha : 0<a) : TerrasClock.orbit (27*J a+20) 8=6561*a-55 := by
  rw [←matchOrbit]
  have S : 27*J a+20=6912*a-61 := by unfold J;omega
  rw [S]
  have E1 : F (6912*a-61)=10368*a-91 := by unfold F;rw [if_pos (by omega)];omega
  have E2 : F (10368*a-91)=15552*a-136 := by unfold F;rw [if_pos (by omega)];omega
  have E3 : F (15552*a-136)=7776*a-68 := by unfold F;rw [if_neg (by omega)];omega
  have E4 : F (7776*a-68)=3888*a-34 := by unfold F;rw [if_neg (by omega)];omega
  have E5 : F (3888*a-34)=1944*a-17 := by unfold F;rw [if_neg (by omega)];omega
  have E6 : F (1944*a-17)=2916*a-25 := by unfold F;rw [if_pos (by omega)];omega
  have E7 : F (2916*a-25)=4374*a-37 := by unfold F;rw [if_pos (by omega)];omega
  have E8 : F (4374*a-37)=6561*a-55 := by unfold F;rw [if_pos (by omega)];omega
  change F (F (F (F (F (F (F (F (6912*a-61))))))))=6561*a-55
  rw [E1,E2,E3,E4,E5,E6,E7,E8]
theorem leftV (a : Nat) (ha:0<a) :
    TerrasClock.orbit (3*J a+2) 6=4*(243*a)-7 := by
  rw [leftSource a ha];omega
theorem rightV (a : Nat) (ha:0<a) :
    TerrasClock.orbit (27*J a+20) 8=27*(243*a)-55 := by
  rw [rightSource a ha];omega
theorem leftEvenPair (a r u : Nat) (ha:0<a) (E:243*a=2+2^(10+2*r)*u) :
    TerrasClock.orbit (3*J a+2) (18+2*r)=729*3^r*u+1 ∧
    TerrasClock.orbit (27*(243*a)-1) (10+2*r)=729*3^r*u+2 := by
  constructor
  · rw [show 18+2*r=6+2*(6+r) by omega,TerrasClock.orbit_add,leftV a ha,E]
    have K : 4*(2+2^(10+2*r)*u)-7=4^(6+r)*u+1 := by
      have P : 2^(10+2*r)=4^(5+r) := by
        rw [show 10+2*r=2*(5+r) by omega,Nat.pow_mul]
      rw [P,show 4^(6+r)=4*4^(5+r) by rw [show 6+r=1+(5+r) by omega,Nat.pow_add],Nat.mul_assoc 4]
      omega
    rw [K,←matchOrbit,AdaptiveLeft.pairRun,Nat.pow_add,show 3^6=729 by decide]
  · rw [E];exact AdaptiveLeft.leftEvenHeight r u
theorem leftOddPair (a r u : Nat) (ha:0<a) (E:243*a=2+2^(9+2*r)*u) :
    TerrasClock.orbit (3*J a+2) (16+2*r)=2*(243*3^r*u)+1 ∧
    TerrasClock.orbit (27*(243*a)-1) (9+2*r)=243*3^r*u+1 := by
  constructor
  · rw [show 16+2*r=6+2*(5+r) by omega,TerrasClock.orbit_add,leftV a ha,E]
    have K : 4*(2+2^(9+2*r)*u)-7=4^(5+r)*(2*u)+1 := by
      have P : 2^(9+2*r)=2*4^(4+r) := by
        rw [show 9+2*r=1+2*(4+r) by omega,Nat.pow_add,Nat.pow_mul]
      rw [P,show 4^(5+r)=4*4^(4+r) by rw [show 5+r=1+(4+r) by omega,Nat.pow_add],show (4*4^(4+r))*(2*u)=4*((2*4^(4+r))*u) by ac_rfl]
      omega
    rw [K,←matchOrbit,AdaptiveLeft.pairRun,Nat.pow_add,show 3^5=243 by decide]
    congr 1;ac_rfl
  · rw [E];exact AdaptiveLeft.leftOddHeight r u
#print axioms leftEvenPair
#print axioms leftOddPair
#print axioms rightV
end ThreeEvenSource
