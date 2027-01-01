import NexoHighShadowV1
import Job38Positive2Delta
namespace HighShadowActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open HighShadow
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
def t167 (u : Nat) := 750800407656625739+1152921504606846976*u
def t1021 (u : Nat) := 236943727+1073741824*u
theorem origin167 (u : Nat) : MinYRec167Gap6DirectActive.origin (t167 u)=A167.at u := by
  simp only [MinYRec167Gap6DirectActive.origin,t167,A167,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem origin1021 (u : Nat) : Q19Second.org (t1021 u)=A1021.at u := by
  simp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,t1021,A1021,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem paid167 (u : Nat) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u))) := by
  let r := t167 u
  have getR : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r getR
  unfold Transfer X Y at H1
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := bridge167 u (origin167 u ▸ getR)
  have EW : MinYRec167Gap6Direct.gapW.at r=W167.at u := by
    simp only [r,t167,MinYRec167Gap6Direct.gapW,WMinPhysicalReuseCore.Prog.at,W167,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  have EZ : MinYRec167Gap6Direct.z.at r=Z167.at u := by
    simp only [r,t167,MinYRec167Gap6Direct.z,WMinPhysicalReuseCore.Prog.at,Z167,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
  rw [←EW,←EZ] at B
  have P:=MinYRec167Gap6OddInverse.actualWith Converges MinYRecDouble1021Active.inv B H1
  have H : z.at (MinYRec167Gap6DirectActive.v r)%128=46 := by simp only [MinYRec167Gap6DirectActive.v,z,Prog.at];omega
  have guard : K16Q64.guard (MinYRec167Gap6DirectActive.v r) := by
    let x := z.at (MinYRec167Gap6DirectActive.v r)
    change x%128=46 at H
    change ReverseQ64.GoodQ x
    refine ⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul];omega
    · simp only [Nat.pow_zero,Nat.one_mul];unfold ReverseQ64.Terminal;omega
  have EL : MinYRec167Gap6Direct.Lorig.at r=y.at (MinYRec167Gap6DirectActive.v r) := by simp only [MinYRec167Gap6Direct.Lorig,WMinPhysicalReuseCore.Prog.at,K16Q64.y,Prog.at,MinYRec167Gap6DirectActive.v];omega
  have ER : MinYRec167Gap6Direct.Rorig.at r=3*y.at (MinYRec167Gap6DirectActive.v r)-1 := by simp only [MinYRec167Gap6Direct.Rorig,WMinPhysicalReuseCore.Prog.at,K16Q64.y,Prog.at,MinYRec167Gap6DirectActive.v];omega
  rw [EL,ER] at P
  obtain ⟨bb,ii,jj,pp⟩:=ExpandedK16.leaves (MinYRec167Gap6DirectActive.v r) (RepairDelta.below get)
  exact K16Q64.conditional _ guard P bb ii jj pp

theorem paid1021 (u : Nat) (get : Get (Q19Second.org (t1021 u))) : Transfer (Q19Second.org (t1021 u)) := by
  have B := bridge1021 u (origin1021 u ▸ get)
  have EZ : Q19Second.z.at (t1021 u)=Z1021.at u := by
    simp only [Q19Second.z,t1021,Prog.at,Z1021,Nat.mul_add,Nat.mul_assoc];omega
  have EH : Q19Second.highZ.at (t1021 u)=H1021.at u := by
    simp only [Q19Second.highZ,Q19Second.z,t1021,Prog.at,H1021,Nat.mul_add,Nat.mul_assoc];omega
  rw [←EZ,←EH] at B
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t1021 u)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t1021 u)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (B (L h)))
#print axioms paid167
#print axioms paid1021
end HighShadowActive
