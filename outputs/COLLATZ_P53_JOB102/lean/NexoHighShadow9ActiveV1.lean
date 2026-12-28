import NexoHighShadow9V1
import Job40HighShadow13Delta
namespace HighShadow9Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def t (u : Nat) := 367+512*u
theorem origin (u : Nat) : Q19Second.org (t u)=HighShadow9.A.at u := by
  simp only [Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,t,HighShadow9.A,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem paid1021 (u : Nat) (get : Get (Q19Second.org (t u))) : Transfer (Q19Second.org (t u)) := by
  have B := HighShadow9.bridge u (origin u ▸ get)
  have EZ : Q19Second.z.at (t u)=HighShadow9.Z.at u := by
    simp only [Q19Second.z,t,Prog.at,HighShadow9.Z,Nat.mul_add,Nat.mul_assoc];omega
  have EH : Q19Second.highZ.at (t u)=HighShadow9.V.at u := by
    simp only [Q19Second.highZ,Q19Second.z,t,Prog.at,HighShadow9.V,Nat.mul_add,Nat.mul_assoc];omega
  rw [←EZ,←EH] at B
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t u)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t u)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (B (L h)))
#print axioms paid1021
end HighShadow9Active
