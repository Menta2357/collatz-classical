import ThreeEvenSource
namespace ThreeEvenOddMeet
open AdaptiveOddRun
theorem residueMeet (n : Nat) (H:n%128=50) : orbit n 7=orbit (2*n-1) 8 := by
  let k := n/128
  have E : n=128*k+50 := by omega
  rw [E,show 2*(128*k+50)-1=256*k+99 by omega]
  have L1 : F (128*k+50)=64*k+25 := by unfold F;rw [if_neg (by omega)];omega
  have L2 : F (64*k+25)=96*k+38 := by unfold F;rw [if_pos (by omega)];omega
  have L3 : F (96*k+38)=48*k+19 := by unfold F;rw [if_neg (by omega)];omega
  have L4 : F (48*k+19)=72*k+29 := by unfold F;rw [if_pos (by omega)];omega
  have L5 : F (72*k+29)=108*k+44 := by unfold F;rw [if_pos (by omega)];omega
  have L6 : F (108*k+44)=54*k+22 := by unfold F;rw [if_neg (by omega)];omega
  have L7 : F (54*k+22)=27*k+11 := by unfold F;rw [if_neg (by omega)];omega
  have R1 : F (256*k+99)=384*k+149 := by unfold F;rw [if_pos (by omega)];omega
  have R2 : F (384*k+149)=576*k+224 := by unfold F;rw [if_pos (by omega)];omega
  have R3 : F (576*k+224)=288*k+112 := by unfold F;rw [if_neg (by omega)];omega
  have R4 : F (288*k+112)=144*k+56 := by unfold F;rw [if_neg (by omega)];omega
  have R5 : F (144*k+56)=72*k+28 := by unfold F;rw [if_neg (by omega)];omega
  have R6 : F (72*k+28)=36*k+14 := by unfold F;rw [if_neg (by omega)];omega
  have R7 : F (36*k+14)=18*k+7 := by unfold F;rw [if_neg (by omega)];omega
  have R8 : F (18*k+7)=27*k+11 := by unfold F;rw [if_pos (by omega)];omega
  change F (F (F (F (F (F (F (128*k+50)))))))=F (F (F (F (F (F (F (F (256*k+99))))))))
  rw [L1,L2,L3,L4,L5,L6,L7,R1,R2,R3,R4,R5,R6,R7,R8]
theorem adaptiveOddMeet (a r u : Nat) (ha:0<a) (E:243*a=2+2^(9+2*r)*u)
    (G:(243*3^r*u+1)%128=50) :
    TerrasClock.orbit (27*(243*a)-1) (16+2*r)=TerrasClock.orbit (3*ThreeEvenSource.J a+2) (24+2*r) := by
  have N := ThreeEvenSource.leftOddPair a r u ha E
  rw [show 16+2*r=(9+2*r)+7 by omega,TerrasClock.orbit_add,N.2,
    show 24+2*r=(16+2*r)+8 by omega,TerrasClock.orbit_add,N.1]
  rw [←matchOrbit,←matchOrbit,show 2*(243*3^r*u)+1=2*(243*3^r*u+1)-1 by omega]
  exact residueMeet _ G
#print axioms adaptiveOddMeet
end ThreeEvenOddMeet
