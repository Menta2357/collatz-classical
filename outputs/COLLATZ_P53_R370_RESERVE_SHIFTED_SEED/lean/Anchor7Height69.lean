import Anchor7AllHeight
namespace NexoAnchor7Height69
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open TerrasClock (orbit orbit_add)
open NexoAnchor7Height (O M Safe pay weightBound originRank rawRank orderParams)
open NexoAnchor7AllHeight (U K1 L1 L2 L3 K3 K4 K5 K6 safeK1 safeL1 safeL2 safeL3 safeK3 safeK4 safeK5 safeK6 formK1 formL1 formL2 formL3 formK3 formK4 formK5 formK6 anchorPay)
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
theorem M_eq (v k z : Nat) (hm : M v=4^(69+k)*z) : 20066+177147*v=4^69*(4^k*z) := by
  unfold M NexoPhase1021Gap15Direct.M at hm
  simpa [Nat.pow_add,Nat.mul_assoc] using hm
theorem U_eq (w k z : Nat) (hu : U.at w=3^(57+k)*z) : U.at w=3^57*(3^k*z) := by
  simpa [Nat.pow_add,Nat.mul_assoc] using hu
theorem downK1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (K1.at w) := by
  have H := weightBound K1 safeK1 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK1, U_eq w k z hu]
  change 4096*(2*(1137+9663676416*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 9663676416 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 1137 (9663676416*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK1
theorem downL1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (L1.at w) := by
  have H := weightBound L1 safeL1 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL1, U_eq w k z hu]
  change 4096*(2*(218443+1855425871872*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 1855425871872 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 218443 (1855425871872*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL1
theorem downL2 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (L2.at w) := by
  have H := weightBound L2 safeL2 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL2, U_eq w k z hu]
  change 4096*(2*(1747549+14843406974976*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 14843406974976 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 1747549 (14843406974976*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL2
theorem downL3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (L3.at w) := by
  have H := weightBound L3 safeL3 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formL3, U_eq w k z hu]
  change 4096*(2*(5242645+44530220924928*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 44530220924928 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 5242645 (44530220924928*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL3
theorem downK3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (K3.at w) := by
  have H := weightBound K3 safeK3 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK3, U_eq w k z hu]
  change 4096*(2*(46075+391378894848*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 391378894848 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 46075 (391378894848*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK3
theorem downK4 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (K4.at w) := by
  have H := weightBound K4 safeK4 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK4, U_eq w k z hu]
  change 4096*(2*(319+2717908992*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 2717908992 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 319 (2717908992*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK4
theorem downK5 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (K5.at w) := by
  have H := weightBound K5 safeK5 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK5, U_eq w k z hu]
  change 4096*(2*(145381+1236950581248*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 1236950581248 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 145381 (1236950581248*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK5
theorem downK6 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) : NewDown (O.at v) (K6.at w) := by
  have H := weightBound K6 safeK6 w
  have L := originRank (O.at v)
  unfold NewDown
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 H)
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left 729 L)
  rw [formK6, U_eq w k z hu]
  change 4096*(2*(2269+19327352832*(3^57*(3^k*z)))+1)<729*(2*(29693+262144*v)+1)
  rw [← Nat.mul_assoc 19327352832 (3^57) (3^k*z)]
  exact rawRank v (3^k*z) (4^k*z) 2269 (19327352832*3^57) (4^69) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK6
theorem physical (v w k z : Nat) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z) :
    orbit (X (O.at v)) (18+2*(69+k)) = orbit (X (NexoAnchor7AllHeight.J w)) 26 ∧
    orbit (Y (O.at v)) (18+2*(69+k)) = orbit (Y (NexoAnchor7AllHeight.J w)) 26 := by
  have hx := (NexoPhase1021Gap15Direct.pref18 v).1
  have hy := (NexoPhase1021Gap15Direct.pref18 v).2
  change orbit (X (O.at v)) 18=2+3*M v at hx
  change orbit (Y (O.at v)) 18=2+27*M v at hy
  have bx := (NexoPhase1021Gap15Direct.block (69+k) z).1
  have byy := (NexoPhase1021Gap15Direct.block (69+k) z).2
  have jx := meet_sound ⟨23,201326592⟩ 26 ⟨2,1594323⟩ 0 (by decide +kernel) (U.at w)
  have jy := meet_sound ⟨209,1811939328⟩ 26 ⟨2,14348907⟩ 0 (by decide +kernel) (U.at w)
  change orbit (23+201326592*U.at w) 26=2+1594323*U.at w at jx
  change orbit (209+1811939328*U.at w) 26=2+14348907*U.at w at jy
  constructor
  · rw [orbit_add,hx,hm,bx]
    have eq : X (NexoAnchor7AllHeight.J w)=23+201326592*U.at w := by unfold X NexoAnchor7AllHeight.J; omega
    rw [eq,jx,hu]
    rw [show 69+k=12+(57+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
  · rw [orbit_add,hy,hm,byy]
    have eq : Y (NexoAnchor7AllHeight.J w)=209+1811939328*U.at w := by unfold Y NexoAnchor7AllHeight.J; omega
    rw [eq,jy,hu]
    rw [show 69+k=12+(57+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
theorem transfer (v w k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z) (hu : U.at w=3^(57+k)*z)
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
  have H := (converges_shift (X (O.at v)) (18+2*(69+k))).mpr hx
  rw [P.1] at H
  have H' := A ((converges_shift (X (NexoAnchor7AllHeight.J w)) 26).mp H)
  have H'' := (converges_shift (Y (NexoAnchor7AllHeight.J w)) 26).mpr H'
  rw [←P.2] at H''
  exact (converges_shift (Y (O.at v)) (18+2*(69+k))).mp H''

theorem uWitness (k z : Nat) : U.at (3^(19+k)*z)=3^(57+k)*z := by
  simp only [U,Prog.at,Nat.zero_add]
  change 3^38*(3^(19+k)*z)=_
  rw [show 57+k=38+(19+k) by omega,Nat.pow_add 3 38 (19+k),Nat.mul_assoc]
theorem allTransfer (v k z : Nat) (hz : 0<z) (hm : M v=4^(69+k)*z)
    (get : Rest28Triple.Get (O.at v)) : Transfer (O.at v) :=
  transfer v (3^(19+k)*z) k z hz hm (uWitness k z) get
end NexoAnchor7Height69
#print axioms NexoAnchor7Height69.allTransfer
