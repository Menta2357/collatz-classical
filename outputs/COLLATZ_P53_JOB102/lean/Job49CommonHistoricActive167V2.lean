import Job49HistoricTargetsGet167V2
namespace CommonHistoricActive167
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open Common75Physical167
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
def t167 (u : Nat) := u
def Historic (u : Nat) : Prop := ∃ n : Nat,
  Common75Cut167.S.at u=JointGate92V7Last22Guard.target n ∨
  Common75Cut167.S.at u=JointGate92V7Last22Guard.target6 n ∨
  Common75Cut167.S.at u=JointGate92V7Last22Guard.target54 n ∨
  Common75Cut167.S.at u=JointGate92V7Last22Guard.target86 n ∨
  Common75Cut167.S.at u=JointGate92V7Last22Guard.target118 n
theorem historicPaid (u : Nat) (hg : Historic u) (get : Get (Common75Cut167.A.at u)) :
    Transfer (Common75Cut167.S.at u) := by
  have rank : NewDown (Common75Cut167.A.at u) (Common75Cut167.S.at u) := AutoRank.sound weights522 ⟨Common75Cut167.A.a,Common75Cut167.A.d,Common75Cut167.S.a,Common75Cut167.S.d⟩ Common75Cut167.rank u
  have gs : Get (Common75Cut167.S.at u) := by
    intro j lj out d
    exact get j lj out (by unfold P53Balance.NewDown at rank d ⊢;omega)
  obtain ⟨n,h|h|h|h|h⟩:=hg <;> rw [h] at gs ⊢
  · exact HistoricTargetGet167.uniform n gs
  · exact HistoricTargetsGet167.uniform6 n gs
  · exact HistoricTargetsGet167.uniform54 n gs
  · exact HistoricTargetsGet167.uniform86 n gs
  · exact HistoricTargetsGet167.uniform118 n gs

theorem origin167 (u : Nat) : MinYRec167Gap6DirectActive.origin (t167 u)=Common75Cut167.A.at u := by
  simp only [MinYRec167Gap6DirectActive.origin,t167,Common75Cut167.A,Prog.at,Nat.mul_add,Nat.mul_assoc]
theorem paid167 (u : Nat) (hg : Historic u) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (t167 u))) := by
  let r := t167 u
  have getR : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r getR
  unfold Transfer X Y at H1
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := Common75Physical167.bridge u (historicPaid u hg (origin167 u ▸ getR))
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
end CommonHistoricActive167
