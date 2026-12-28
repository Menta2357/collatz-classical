import Job47Common75Admit167
namespace Common75Physical167
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Common75Cut167
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def W : Prog := ⟨67592442976689896635391269864167235122787518174901381961469681351302175644696207683844,76177348045866392339289727720615561750424801402395196724001565744957137343033038019601⟩
def Z : Prog := ⟨67592442976689896635391269864167235122787518174901381961469681351302175644696207683838,76177348045866392339289727720615561750424801402395196724001565744957137343033038019601⟩
theorem bridge (t : Nat) (pay : Transfer (S.at t)) : Converges (W.at t) → Converges (Z.at t) := by
  have L := shift_meet W 0 (xp S) 11 (by decide +kernel) t
  rw [xp_at] at L
  have R := shift_meet (yp S) 11 Z 0 (by decide +kernel) t
  rw [yp_at] at R
  exact fun H => R (pay (L H))
#print axioms bridge
end Common75Physical167
namespace Common75Active167
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open Common75Physical167
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
def t167 (u : Nat) := u
theorem origin167 (u : Nat) : MinYRec167Gap6DirectActive.origin (t167 u)=Common75Cut167.A.at u := by
  simp only [MinYRec167Gap6DirectActive.origin,t167,Common75Cut167.A,Prog.at,Nat.mul_add,Nat.mul_assoc]
theorem paid167 (u : Nat) (hg : u%4≠2) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u))) := by
  let r := t167 u
  have getR : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r getR
  unfold Transfer X Y at H1
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := Common75Physical167.bridge u (Common75Admit167.paid u hg (origin167 u ▸ getR))
  have EW : MinYRec167Gap6Direct.gapW.at r=Common75Physical167.W.at u := by
    simp only [r,t167,MinYRec167Gap6Direct.gapW,WMinPhysicalReuseCore.Prog.at,Common75Physical167.W,Prog.at,Nat.mul_add,Nat.mul_assoc]
  have EZ : MinYRec167Gap6Direct.z.at r=Common75Physical167.Z.at u := by
    simp only [r,t167,MinYRec167Gap6Direct.z,WMinPhysicalReuseCore.Prog.at,Common75Physical167.Z,Prog.at,Nat.mul_add,Nat.mul_assoc]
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


#print axioms paid167
end Common75Active167
