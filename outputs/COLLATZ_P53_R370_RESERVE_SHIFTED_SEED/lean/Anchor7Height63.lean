import Anchor7AllHeight
import Q19Strict
import StrictLegacyBridge
namespace NexoAnchor7Height63
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open TerrasClock (orbit orbit_add)
open NexoAnchor7Height (O M Safe pay weightBound originRank margin orderParams)
open NexoAnchor7AllHeight (U K1 L1 L2 L3 K3 K4 K5 K6 safeK1 safeL1 safeL2 safeL3 safeK3 safeK4 safeK5 safeK6 formK1 formL1 formL2 formL3 formK3 formK4 formK5 formK6 t s eqK1 eqL1 eqL2 eqL3 eqK3 eqK4 eqK5 eqK6)
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
theorem M_eq (v k z : Nat) (hm : M v=4^(63+k)*z) : 20066+177147*v=4^63*(4^k*z) := by
  unfold M NexoPhase1021Gap15Direct.M at hm
  simpa [Nat.pow_add,Nat.mul_assoc] using hm
theorem U_eq (w k z : Nat) (hu : U.at w=3^(51+k)*z) : U.at w=3^51*(3^k*z) := by
  simpa [Nat.pow_add,Nat.mul_assoc] using hu
theorem rawStrict (v x y b c A : Nat) (hx : 0<x) (hxy : x≤y)
    (hm : 20066+177147*v=A*y)
    (base : 177147*(2*b+1)+2*262144*20066+177147*2*c <
      (2*29693+1)*177147+2*262144*A)
    (slope : 177147*2*c≤2*262144*A) :
      2*(b+c*x)+1<2*(29693+262144*v)+1 := by
  have H := margin _ _ _ _ x y hx hxy base slope
  have RE : 177147*(2*(29693+262144*v)+1)+2*262144*20066 =
      (2*29693+1)*177147+2*262144*(A*y) := by rw [←hm]; omega
  have L : 177147*(2*b+1)+2*262144*20066+177147*2*c*x =
      177147*(2*(b+c*x)+1)+2*262144*20066 := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_mul]
    omega
  rw [L,Nat.mul_assoc (2*262144) A y,←RE] at H
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right H)
theorem payStrict {i : Nat} (p : Prog) (ok : Safe p) (w : Nat) (down : newRank (p.at w)<newRank i)
    (get : NexoStrictLegacyBridge.Get i) : Transfer (p.at w) :=
  NexoQ19Strict.payExactStrict ok.1 ok.2.1 down
    ⟨Q19Exact.notPhase w ok.2.2.2.1,Q19Exact.notPhase w ok.2.2.2.2.1⟩ ok.2.2.1 get
theorem downK1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (K1.at w)<newRank (O.at v) := by
  have H := weightBound K1 safeK1 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formK1, U_eq w k z hu]
  change 2*(1137+9663676416*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 9663676416 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 1137 (9663676416*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK1
theorem downL1 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (L1.at w)<newRank (O.at v) := by
  have H := weightBound L1 safeL1 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formL1, U_eq w k z hu]
  change 2*(218443+1855425871872*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 1855425871872 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 218443 (1855425871872*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL1
theorem downL2 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (L2.at w)<newRank (O.at v) := by
  have H := weightBound L2 safeL2 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formL2, U_eq w k z hu]
  change 2*(1747549+14843406974976*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 14843406974976 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 1747549 (14843406974976*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL2
theorem downL3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (L3.at w)<newRank (O.at v) := by
  have H := weightBound L3 safeL3 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formL3, U_eq w k z hu]
  change 2*(5242645+44530220924928*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 44530220924928 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 5242645 (44530220924928*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downL3
theorem downK3 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (K3.at w)<newRank (O.at v) := by
  have H := weightBound K3 safeK3 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formK3, U_eq w k z hu]
  change 2*(46075+391378894848*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 391378894848 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 46075 (391378894848*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK3
theorem downK4 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (K4.at w)<newRank (O.at v) := by
  have H := weightBound K4 safeK4 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formK4, U_eq w k z hu]
  change 2*(319+2717908992*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 2717908992 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 319 (2717908992*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK4
theorem downK5 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (K5.at w)<newRank (O.at v) := by
  have H := weightBound K5 safeK5 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formK5, U_eq w k z hu]
  change 2*(145381+1236950581248*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 1236950581248 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 145381 (1236950581248*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK5
theorem downK6 (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) : newRank (K6.at w)<newRank (O.at v) := by
  have H := weightBound K6 safeK6 w
  have L := originRank (O.at v)
  apply Nat.lt_of_le_of_lt H
  apply Nat.lt_of_lt_of_le _ L
  rw [formK6, U_eq w k z hu]
  change 2*(2269+19327352832*(3^51*(3^k*z)))+1<2*(29693+262144*v)+1
  rw [← Nat.mul_assoc 19327352832 (3^51) (3^k*z)]
  exact rawStrict v (3^k*z) (4^k*z) 2269 (19327352832*3^51) (4^63) (orderParams k z hz).1 (orderParams k z hz).2
    (M_eq v k z hm) (by decide +kernel) (by decide +kernel)
#check downK6
theorem anchorPayStrict (i w : Nat) (get : NexoStrictLegacyBridge.Get i)
    (dK1 : newRank (K1.at w)<newRank i)
    (dL1 : newRank (L1.at w)<newRank i)
    (dL2 : newRank (L2.at w)<newRank i)
    (dL3 : newRank (L3.at w)<newRank i)
    (dK3 : newRank (K3.at w)<newRank i)
    (dK4 : newRank (K4.at w)<newRank i)
    (dK5 : newRank (K5.at w)<newRank i)
    (dK6 : newRank (K6.at w)<newRank i)
    : Transfer (NexoAnchor7AllHeight.J w) := by
  have PK1 := payStrict K1 safeK1 w dK1 get
  rw [eqK1] at PK1
  have PL1 := payStrict L1 safeL1 w dL1 get
  rw [eqL1] at PL1
  have PL2 := payStrict L2 safeL2 w dL2 get
  rw [eqL2] at PL2
  have PL3 := payStrict L3 safeL3 w dL3 get
  rw [eqL3] at PL3
  have PK3 := payStrict K3 safeK3 w dK3 get
  rw [eqK3] at PK3
  have PK4 := payStrict K4 safeK4 w dK4 get
  rw [eqK4] at PK4
  have PK5 := payStrict K5 safeK5 w dK5 get
  rw [eqK5] at PK5
  have PK6 := payStrict K6 safeK6 w dK6 get
  rw [eqK6] at PK6
  have P2 : Transfer (109221+28311552*t w) := by
    rw [NexoAnchor7AllHeight.branchEq]
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path2_0 (s w)) (P53Repair677.path2_1 (s w))).mp hx
    have y0 := PL1 x0
    have x1 := (P53Three.meeting (P53Repair677.path2_2 (s w)) (P53Repair677.path2_3 (s w))).mp y0
    have y1 := PL2 x1
    have x2 := (P53Three.meeting (P53Repair677.path2_4 (s w)) (P53Repair677.path2_5 (s w))).mp y1
    have y2 := PL3 x2
    exact (P53Three.meeting (P53Repair677.path2_6 (s w)) (P53Repair677.path2_7 (s w))).mp y2
  rw [NexoAnchor7AllHeight.anchorEq]
  intro hx
  have x0 := (P53Three.meeting (PhaseSeven.p00 (t w)) (PhaseSeven.p01 (t w))).mp hx
  have x1 := (P53Three.meeting (PhaseSeven.p02 (t w)) (PhaseSeven.p03 (t w))).mp (PK1 x0)
  have x2 := (P53Three.meeting (PhaseSeven.p04 (t w)) (PhaseSeven.p05 (t w))).mp (P2 x1)
  have x3 := (P53Three.meeting (PhaseSeven.p06 (t w)) (PhaseSeven.p07 (t w))).mp (PK3 x2)
  have x4 := (P53Three.meeting (PhaseSeven.p08 (t w)) (PhaseSeven.p09 (t w))).mp (PK4 x3)
  have x5 := (P53Three.meeting (PhaseSeven.p10 (t w)) (PhaseSeven.p11 (t w))).mp (PK5 x4)
  exact (P53Three.meeting (PhaseSeven.p12 (t w)) (PhaseSeven.p13 (t w))).mp (PK6 x5)
theorem physical (v w k z : Nat) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z) :
    orbit (X (O.at v)) (18+2*(63+k)) = orbit (X (NexoAnchor7AllHeight.J w)) 26 ∧
    orbit (Y (O.at v)) (18+2*(63+k)) = orbit (Y (NexoAnchor7AllHeight.J w)) 26 := by
  have hx := (NexoPhase1021Gap15Direct.pref18 v).1
  have hy := (NexoPhase1021Gap15Direct.pref18 v).2
  change orbit (X (O.at v)) 18=2+3*M v at hx
  change orbit (Y (O.at v)) 18=2+27*M v at hy
  have bx := (NexoPhase1021Gap15Direct.block (63+k) z).1
  have byy := (NexoPhase1021Gap15Direct.block (63+k) z).2
  have jx := meet_sound ⟨23,201326592⟩ 26 ⟨2,1594323⟩ 0 (by decide +kernel) (U.at w)
  have jy := meet_sound ⟨209,1811939328⟩ 26 ⟨2,14348907⟩ 0 (by decide +kernel) (U.at w)
  change orbit (23+201326592*U.at w) 26=2+1594323*U.at w at jx
  change orbit (209+1811939328*U.at w) 26=2+14348907*U.at w at jy
  constructor
  · rw [orbit_add,hx,hm,bx]
    have eq : X (NexoAnchor7AllHeight.J w)=23+201326592*U.at w := by unfold X NexoAnchor7AllHeight.J; omega
    rw [eq,jx,hu]
    rw [show 63+k=12+(51+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
  · rw [orbit_add,hy,hm,byy]
    have eq : Y (NexoAnchor7AllHeight.J w)=209+1811939328*U.at w := by unfold Y NexoAnchor7AllHeight.J; omega
    rw [eq,jy,hu]
    rw [show 63+k=12+(51+k) by omega,Nat.pow_add,show 3^12=531441 by decide]
    simp only [Nat.mul_assoc]
    omega
theorem transfer (v w k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z) (hu : U.at w=3^(51+k)*z)
    (get : NexoStrictLegacyBridge.Get (O.at v)) : Transfer (O.at v) := by
  have P := physical v w k z hm hu
  have A := anchorPayStrict (O.at v) w get
    (downK1 v w k z hz hm hu)
    (downL1 v w k z hz hm hu)
    (downL2 v w k z hz hm hu)
    (downL3 v w k z hz hm hu)
    (downK3 v w k z hz hm hu)
    (downK4 v w k z hz hm hu)
    (downK5 v w k z hz hm hu)
    (downK6 v w k z hz hm hu)
  intro hx
  have H := (converges_shift (X (O.at v)) (18+2*(63+k))).mpr hx
  rw [P.1] at H
  have H' := A ((converges_shift (X (NexoAnchor7AllHeight.J w)) 26).mp H)
  have H'' := (converges_shift (Y (NexoAnchor7AllHeight.J w)) 26).mpr H'
  rw [←P.2] at H''
  exact (converges_shift (Y (O.at v)) (18+2*(63+k))).mp H''

theorem uWitness (k z : Nat) : U.at (3^(13+k)*z)=3^(51+k)*z := by
  simp only [U,Prog.at,Nat.zero_add]
  change 3^38*(3^(13+k)*z)=_
  rw [show 51+k=38+(13+k) by omega,Nat.pow_add 3 38 (13+k),Nat.mul_assoc]
theorem allTransfer (v k z : Nat) (hz : 0<z) (hm : M v=4^(63+k)*z)
    (get : NexoStrictLegacyBridge.Get (O.at v)) : Transfer (O.at v) :=
  transfer v (3^(13+k)*z) k z hz hm (uWitness k z) get
end NexoAnchor7Height63
#print axioms NexoAnchor7Height63.allTransfer
