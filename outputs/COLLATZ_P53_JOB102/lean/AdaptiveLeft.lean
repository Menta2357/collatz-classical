import AdaptiveOddRunTerras
namespace AdaptiveLeft
open AdaptiveOddRun
theorem prefix9 (x:Nat) : orbit (512*x+53) 9=9*x+1 := by
  have E1 : F (512*x+53)=768*x+80 := by unfold F; rw [if_pos (by omega)];omega
  have E2 : F (768*x+80)=384*x+40 := by unfold F; rw [if_neg (by omega)];omega
  have E3 : F (384*x+40)=192*x+20 := by unfold F; rw [if_neg (by omega)];omega
  have E4 : F (192*x+20)=96*x+10 := by unfold F; rw [if_neg (by omega)];omega
  have E5 : F (96*x+10)=48*x+5 := by unfold F; rw [if_neg (by omega)];omega
  have E6 : F (48*x+5)=72*x+8 := by unfold F; rw [if_pos (by omega)];omega
  have E7 : F (72*x+8)=36*x+4 := by unfold F; rw [if_neg (by omega)];omega
  have E8 : F (36*x+4)=18*x+2 := by unfold F; rw [if_neg (by omega)];omega
  have E9 : F (18*x+2)=9*x+1 := by unfold F; rw [if_neg (by omega)];omega
  change F (F (F (F (F (F (F (F (F (512*x+53)))))))))=9*x+1
  rw [E1,E2,E3,E4,E5,E6,E7,E8,E9]
theorem pairStep (x:Nat) : orbit (4*x+1) 2=3*x+1 := by
  have E1 : F (4*x+1)=6*x+2 := by unfold F;rw [if_pos (by omega)];omega
  have E2 : F (6*x+2)=3*x+1 := by unfold F;rw [if_neg (by omega)];omega
  change F (F (4*x+1))=3*x+1
  rw [E1,E2]
theorem pairRun (r x:Nat) : orbit (4^r*x+1) (2*r)=3^r*x+1 := by
  induction r generalizing x with
  | zero => simp [orbit]
  | succ r ih =>
    rw [show 4^(r+1)*x+1=4*(4^r*x)+1 by rw [Nat.pow_succ];congr 1;ac_rfl,
      show 2*(r+1)=2+2*r by omega,add,pairStep,
      show 3*(4^r*x)+1=4^r*(3*x)+1 by congr 1;ac_rfl,ih]
    rw [Nat.pow_succ,Nat.mul_assoc]
theorem leftOddHeight (r u:Nat) :
    TerrasClock.orbit (27*(2+2^(9+2*r)*u)-1) (9+2*r) =243*3^r*u+1 := by
  rw [←matchOrbit]
  have P : 2^(9+2*r)=512*4^r := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [P]
  have E : 27*(2+512*4^r*u)-1=512*(27*4^r*u)+53 := by
    rw [Nat.mul_add,show 27*(512*4^r*u)=512*(27*4^r*u) by ac_rfl];omega
  rw [E,add,prefix9,
    show 9*(27*4^r*u)+1=4^r*(243*u)+1 by rw [show 9*(27*4^r*u)=4^r*(9*27*u) by ac_rfl],pairRun]
  congr 1; ac_rfl
theorem leftEvenHeight (r u:Nat) :
    TerrasClock.orbit (27*(2+2^(10+2*r)*u)-1) (10+2*r) =729*3^r*u+2 := by
  have P : 2^(10+2*r)=2^(9+2*r)*2 := by
    rw [show 10+2*r=9+2*r+1 by omega,Nat.pow_succ]
  rw [P,show 2^(9+2*r)*2*u=2^(9+2*r)*(2*u) by ac_rfl,
    show 10+2*r=(9+2*r)+1 by omega,TerrasClock.orbit_add,leftOddHeight]
  change TerrasClock.shortcut (243*3^r*(2*u)+1)=729*3^r*u+2
  rw [←show F (243*3^r*(2*u)+1)=TerrasClock.shortcut (243*3^r*(2*u)+1) from rfl]
  rw [show 243*3^r*(2*u)+1=486*(3^r*u)+1 by
    rw [show 243*3^r*(2*u)=(243*2)*(3^r*u) by ac_rfl]]
  rw [show 729*3^r*u=729*(3^r*u) by ac_rfl]
  generalize 3^r*u=w
  unfold F
  rw [if_pos (by omega)]
  omega
#print axioms leftOddHeight
#print axioms leftEvenHeight
end AdaptiveLeft
