import Anchor7HeightLeaves
import NexoPhase1021Gap15Direct
namespace NexoAnchor7Height
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open TerrasClock (orbit orbit_add)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem powBound (k : Nat) : 3^k ≤ 4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right 3 ih) (Nat.mul_le_mul_left _ (by decide))
def O := NexoPhase1021Gap15Direct.O
def M := NexoPhase1021Gap15Direct.M
theorem orderParams (k z : Nat) (hz : 0<z) : 0<3^k*z ∧ 3^k*z≤4^k*z :=
  ⟨Nat.mul_pos (Nat.pow_pos (by decide)) hz,Nat.mul_le_mul_right z (powBound k)⟩
theorem M_eq (v k z : Nat) (hm : M v=4^(94+k)*z) : 20066+177147*v=4^94*(4^k*z) := by
  unfold M NexoPhase1021Gap15Direct.M at hm
  simpa [Nat.pow_add,Nat.mul_assoc] using hm
theorem U_eq (w k z : Nat) (hu : U.at w=3^(82+k)*z) : U.at w=3^82*(3^k*z) := by
  simpa [Nat.pow_add,Nat.mul_assoc] using hu
#check orderParams
theorem margin (a b c d x y : Nat) (hx : 0<x) (hxy : x≤y)
    (base : a+b<c+d) (slope : b≤d) : a+b*x<c+d*y := by
  let t := x-1
  have E : x=1+t := by dsimp [t]; omega
  have H : b*t≤d*t := Nat.mul_le_mul_right t slope
  have H' : d*x≤d*y := Nat.mul_le_mul_left d hxy
  have H'' : a+b*x<c+d*x := by
    rw [E,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
    omega
  omega
#check margin
theorem rawRank (v x y b c A : Nat) (hx : 0<x) (hxy : x≤y)
    (hm : 20066+177147*v=A*y)
    (base : 4096*177147*(2*b+1)+729*2*262144*20066+4096*177147*2*c <
      729*((2*29693+1)*177147)+729*2*262144*A)
    (slope : 4096*177147*2*c≤729*2*262144*A) :
      4096*(2*(b+c*x)+1)<729*(2*(29693+262144*v)+1) := by
  have H := margin _ _ _ _ x y hx hxy base slope
  have RE : 177147*(2*(29693+262144*v)+1)+2*262144*20066 =
      (2*29693+1)*177147+2*262144*(A*y) := by rw [←hm]; omega
  have R : 729*(177147*(2*(29693+262144*v)+1)+2*262144*20066)=
      729*((2*29693+1)*177147+2*262144*(A*y)) := congrArg (fun n : Nat => 729*n) RE
  simp only [Nat.mul_add] at R
  have L : (4096*177147*(2*b+1)+729*2*262144*20066)+4096*177147*2*c*x =
      177147*(4096*(2*(b+c*x)+1))+729*(2*262144*20066) := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_mul]
    omega
  rw [L] at H
  have R' : 729*((2*29693+1)*177147)+729*2*262144*A*y =
      729*((2*29693+1)*177147)+729*(2*262144*(A*y)) := by ac_rfl
  rw [R',←R] at H
  have C : 177147*(4096*(2*(b+c*x)+1)) < 177147*(729*(2*(29693+262144*v)+1)) := by
    rw [Nat.mul_left_comm 177147 729]
    omega
  exact Nat.lt_of_mul_lt_mul_left C
#check rawRank
theorem formK1 (w : Nat) : K1.at w=1137+9663676416*U.at w := by dsimp [K1,U,Prog.at]; omega
theorem downK1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (K1.at w) := by
  have H := weightBound K1 safeK1 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK1, U_eq w k z hu]
  change 4096*(2*(1137+9663676416*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 9663676416 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 1137 (9663676416*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK1
theorem formL1 (w : Nat) : L1.at w=218443+1855425871872*U.at w := by dsimp [L1,U,Prog.at]; omega
theorem downL1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (L1.at w) := by
  have H := weightBound L1 safeL1 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL1, U_eq w k z hu]
  change 4096*(2*(218443+1855425871872*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 1855425871872 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 218443 (1855425871872*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL1
theorem formL2 (w : Nat) : L2.at w=1747549+14843406974976*U.at w := by dsimp [L2,U,Prog.at]; omega
theorem downL2 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (L2.at w) := by
  have H := weightBound L2 safeL2 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL2, U_eq w k z hu]
  change 4096*(2*(1747549+14843406974976*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 14843406974976 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 1747549 (14843406974976*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL2
theorem formL3 (w : Nat) : L3.at w=5242645+44530220924928*U.at w := by dsimp [L3,U,Prog.at]; omega
theorem downL3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (L3.at w) := by
  have H := weightBound L3 safeL3 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL3, U_eq w k z hu]
  change 4096*(2*(5242645+44530220924928*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 44530220924928 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 5242645 (44530220924928*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL3
theorem formK3 (w : Nat) : K3.at w=46075+391378894848*U.at w := by dsimp [K3,U,Prog.at]; omega
theorem downK3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (K3.at w) := by
  have H := weightBound K3 safeK3 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK3, U_eq w k z hu]
  change 4096*(2*(46075+391378894848*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 391378894848 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 46075 (391378894848*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK3
theorem formK4 (w : Nat) : K4.at w=319+2717908992*U.at w := by dsimp [K4,U,Prog.at]; omega
theorem downK4 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (K4.at w) := by
  have H := weightBound K4 safeK4 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK4, U_eq w k z hu]
  change 4096*(2*(319+2717908992*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 2717908992 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 319 (2717908992*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK4
theorem formK5 (w : Nat) : K5.at w=145381+1236950581248*U.at w := by dsimp [K5,U,Prog.at]; omega
theorem downK5 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (K5.at w) := by
  have H := weightBound K5 safeK5 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK5, U_eq w k z hu]
  change 4096*(2*(145381+1236950581248*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 1236950581248 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 145381 (1236950581248*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK5
theorem formK6 (w : Nat) : K6.at w=2269+19327352832*U.at w := by dsimp [K6,U,Prog.at]; omega
theorem downK6 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) : NewDown (O.at v) (K6.at w) := by
  have H := weightBound K6 safeK6 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK6, U_eq w k z hu]
  change 4096*(2*(2269+19327352832*(3^82*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 19327352832 (3^82) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 2269 (19327352832*3^82) (4^94) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK6
theorem physical (v w k z : Nat) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z) :
    orbit (X (O.at v)) (18+2*(94+k)) = orbit (X (J w)) 26 ∧
    orbit (Y (O.at v)) (18+2*(94+k)) = orbit (Y (J w)) 26 := by
  have hx := (NexoPhase1021Gap15Direct.pref18 v).1
  have hy := (NexoPhase1021Gap15Direct.pref18 v).2
  change orbit (X (O.at v)) 18=2+3*M v at hx
  change orbit (Y (O.at v)) 18=2+27*M v at hy
  have bx := (NexoPhase1021Gap15Direct.block (94+k) z).1
  have byy := (NexoPhase1021Gap15Direct.block (94+k) z).2
  have jx := meet_sound ⟨23,201326592⟩ 26 ⟨2,1594323⟩ 0 (by decide +kernel) (U.at w)
  have jy := meet_sound ⟨209,1811939328⟩ 26 ⟨2,14348907⟩ 0 (by decide +kernel) (U.at w)
  change orbit (23+201326592*U.at w) 26=2+1594323*U.at w at jx
  change orbit (209+1811939328*U.at w) 26=2+14348907*U.at w at jy
  constructor
  · rw [orbit_add,hx,hm,bx]
    have eq : X (J w)=23+201326592*U.at w := by unfold X J; omega
    rw [eq,jx,hu]
    rw [show 94+k=12+(82+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
  · rw [orbit_add,hy,hm,byy]
    have eq : Y (J w)=209+1811939328*U.at w := by unfold Y J; omega
    rw [eq,jy,hu]
    rw [show 94+k=12+(82+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
theorem transfer (v w k z : Nat) (hz : 0<z) (hm : M v=4^(94+k)*z) (hu : U.at w=3^(82+k)*z)
    (get : Rest28Triple.Get (O.at v)) : Transfer (O.at v) := by
  have P := physical v w k z hm hu
  have A := anchorPay (O.at v) w get
    (downK1 v w k z hz hm hu)
    (downL1 v w k z hz hm hu)
    (downL2 v w k z hz hm hu)
    (downL3 v w k z hz hm hu)
    (downK3 v w k z hz hm hu)
    (downK4 v w k z hz hm hu)
    (downK5 v w k z hz hm hu)
    (downK6 v w k z hz hm hu)
  intro hx
  have H := (converges_shift (X (O.at v)) (18+2*(94+k))).mpr hx
  rw [P.1] at H
  have H' := A ((converges_shift (X (J w)) 26).mp H)
  have H'' := (converges_shift (Y (J w)) 26).mpr H'
  rw [←P.2] at H''
  exact (converges_shift (Y (O.at v)) (18+2*(94+k))).mp H''
end NexoAnchor7Height
#print axioms NexoAnchor7Height.transfer
