import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6CrossCycle101
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 177358887+268435456*t
def W : Prog := ⟨13510729731618931272691649114452692851102349676712369400016345848252605093168652472081325227931,20448701159562853942672144776799278919171439758161394124817066445461548863131701983856931373056⟩
def Z : Prog := ⟨13510729731618931272691649114452692851102349676712369400016345848252605093168652472081325227925,20448701159562853942672144776799278919171439758161394124817066445461548863131701983856931373056⟩
def J1 : Prog := ⟨8115591226423810554211112351067271526740953023887010708634086161229126771509966632323508436965,12283074491078968937793451710258185027040144310299399431114938929627065010773354801887694708736⟩
def X1 : Prog := ⟨3*J1.a+2,3*J1.d⟩
def Y1 : Prog := ⟨27*J1.a+20,27*J1.d⟩
def T0 : Prog := ⟨320977973310707351021044970916234860188484958464281185253594228056425424068509422469826261423,485805192274119376934213666274859857026490082585083668906401393212789192320625849098097300492⟩
theorem l0 : run W 26=some T0 := by decide +kernel
theorem r0 : run X1 11=some T0 := by decide +kernel
def T1 : Prog := ⟨2166601319847274619392053553684585306272273469633898000461761039380871612462438601671327264605,3279185047850305794305942247355304034928808057449314765118209404186327048164224481412156778321⟩
theorem l1 : run Z 28=some T1 := by decide +kernel
theorem r1 : run Y1 13=some T1 := by decide +kernel

theorem bridge (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat)
    (H1 : C (3*J1.at t+2) → C (27*J1.at t+20)) :
    C (MinYRec167Gap6Direct.gapW.at (refineT t)) →
      C (MinYRec167Gap6Direct.z.at (refineT t)) := by
  have EW : W.at t=MinYRec167Gap6Direct.gapW.at (refineT t) := by simp only [W,MinYRec167Gap6Direct.gapW,refineT,Prog.at];omega
  have EZ : Z.at t=MinYRec167Gap6Direct.z.at (refineT t) := by simp only [Z,MinYRec167Gap6Direct.z,refineT,Prog.at];omega
  have EX1 : X1.at t=3*J1.at t+2 := by simp only [X1,J1,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  have EY1 : Y1.at t=27*J1.at t+20 := by simp only [Y1,J1,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  rw [←EX1,←EY1] at H1
  rw [←EW,←EZ]
  intro H
  have A1 := (runSound C I t 11 X1 T0 r0).mpr ((runSound C I t 26 W T0 l0).mp H)
  exact (runSound C I t 28 Z T1 l1).mpr ((runSound C I t 13 Y1 T1 r1).mp (H1 A1))
end MinYRec167Gap6CrossCycle101
namespace MinYRec167Gap6CrossCycle101Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6CrossCycle101
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def O : Nat := 237307684075283465463323088165963553928009463157251765167277683939305647660412410531837975574346770599
def OD : Nat := 359168898417595290558380903025096439735400966481738649538232362762947305220217738117675752148189577216
def P1 : Prog := ⟨J1.a,J1.d⟩
def bank : List Prog := [P1]
def admissibleOK (g : Prog) : Prop :=
  Q19Exact.checkLeaf g ∧ Q19Exact.separate g ∧
  AutoRank.check weights522 ⟨O,OD,g.a,g.d⟩=true ∧
  Q19Exact.neq g 167 ∧ Q19Exact.neq g 1021 ∧
  JointGate92V7Last22Guard.AvoidGate g.a g.d
instance (g : Prog) : Decidable (admissibleOK g) := by unfold admissibleOK; infer_instance
theorem admissibleBank : bank.all (fun g => decide (admissibleOK g))=true := by decide +kernel
theorem leaf {g : Prog} (mem : g∈bank) (t : Nat) (get : Get (MinYRec167Gap6DirectActive.origin (refineT t))) : Transfer (g.at t) := by
  have good : admissibleOK g := of_decide_eq_true (List.all_eq_true.mp admissibleBank g mem)
  obtain ⟨ok,sep,price,off1,off2,gate⟩ := good
  have down : NewDown (MinYRec167Gap6DirectActive.origin (refineT t)) (g.at t) := by
    have e : MinYRec167Gap6DirectActive.origin (refineT t)=O+OD*t := by unfold O OD refineT MinYRec167Gap6DirectActive.origin;omega
    rw [e]
    exact AutoRank.sound weights522 ⟨O,OD,g.a,g.d⟩ price t
  exact Q19Exact.payExact (p:=g) (w:=t) ok sep down
    ⟨Q19Exact.notPhase t off1,Q19Exact.notPhase t off2⟩ gate get
theorem paid (t : Nat) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT t)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT t))) := by
  let r := refineT t
  have getR : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r getR
  have H2:=leaf (g:=P1) (by decide +kernel) t getR
  unfold Transfer X Y at H1 H2
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := MinYRec167Gap6CrossCycle101.bridge Converges MinYRecDouble1021Active.inv t H2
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
end MinYRec167Gap6CrossCycle101Active
#print axioms MinYRec167Gap6CrossCycle101.bridge
#print axioms MinYRec167Gap6CrossCycle101Active.admissibleBank
#print axioms MinYRec167Gap6CrossCycle101Active.paid
