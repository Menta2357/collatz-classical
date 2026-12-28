import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6CrossCycleInterval485
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 2689061805735+4398046511104*t
def W : Prog := ⟨204845597092388647029417095908370359336202881097576375574909108179063229895184123514395869591895579,335031519798277798996740420023079385811704868997716281341002816642442016573549805303511963616149504⟩
def Z : Prog := ⟨204845597092388647029417095908370359336202881097576375574909108179063229895184123514395869591895573,335031519798277798996740420023079385811704868997716281341002816642442016573549805303511963616149504⟩
def J1 : Prog := ⟨16424676899080100119566165879737325800611210282898589997672153599826531295956764758664627525722085,26863083911989705066954278890334650654136795606624786555848371439094391178561326951728388328005632⟩
def J2 : Prog := ⟨2214830504646323953571786516655278567219868882921897107175807115881134886855601924328899237707247417,3622426064313080887382542430775661862694463038839016485028968869614176996457191611334303821942751232⟩
def X1 : Prog := ⟨3*J1.a+2,3*J1.d⟩
def Y1 : Prog := ⟨27*J1.a+20,27*J1.d⟩
def X2 : Prog := ⟨3*J2.a+2,3*J2.d⟩
def Y2 : Prog := ⟨27*J2.a+20,27*J2.d⟩
def T0 : Prog := ⟨649608803137445366057060271610704780199955094196672748931369356243139177232665012427653725382563,1062455955503499077355125288143118507316933810613577983898299846956369963605208731977538796176004⟩
theorem l0 : run W 40=some T0 := by decide +kernel
theorem r0 : run X1 11=some T0 := by decide +kernel
def T1 : Prog := ⟨4384859421177756220885156833372257266349696885827541055286743154641189446320488833886662646332300,7171577699648618772147095694966049924389303221641651391313523966955497254335158940848386874188027⟩
theorem l1 : run Y1 13=some T1 := by decide +kernel
theorem r1 : run X2 28=some T1 := by decide +kernel
def T2 : Prog := ⟨8769718842355512441770313666744514532699393771655082110573486309282378892640977667773325292664597,14343155399297237544294191389932099848778606443283302782627047933910994508670317881696773748376054⟩
theorem l2 : run Z 41=some T2 := by decide +kernel
theorem r2 : run Y2 27=some T2 := by decide +kernel

theorem bridge (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat)
    (H1 : C (3*J1.at t+2) → C (27*J1.at t+20))
    (H2 : C (3*J2.at t+2) → C (27*J2.at t+20)) :
    C (MinYRec167Gap6Direct.gapW.at (refineT t)) →
      C (MinYRec167Gap6Direct.z.at (refineT t)) := by
  have EW : W.at t=MinYRec167Gap6Direct.gapW.at (refineT t) := by simp only [W,MinYRec167Gap6Direct.gapW,refineT,Prog.at];omega
  have EZ : Z.at t=MinYRec167Gap6Direct.z.at (refineT t) := by simp only [Z,MinYRec167Gap6Direct.z,refineT,Prog.at];omega
  have EX1 : X1.at t=3*J1.at t+2 := by simp only [X1,J1,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  have EY1 : Y1.at t=27*J1.at t+20 := by simp only [Y1,J1,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  rw [←EX1,←EY1] at H1
  have EX2 : X2.at t=3*J2.at t+2 := by simp only [X2,J2,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  have EY2 : Y2.at t=27*J2.at t+20 := by simp only [Y2,J2,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  rw [←EX2,←EY2] at H2

  rw [←EW,←EZ]
  intro H
  have A1 := (runSound C I t 11 X1 T0 r0).mpr ((runSound C I t 40 W T0 l0).mp H)
  have A2 := (runSound C I t 28 X2 T1 r1).mpr ((runSound C I t 13 Y1 T1 l1).mp (H1 A1))
  exact (runSound C I t 41 Z T2 l2).mpr ((runSound C I t 27 Y2 T2 r2).mp (H2 A2))
end MinYRec167Gap6CrossCycleInterval485
namespace MinYRec167Gap6CrossCycleInterval485Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6CrossCycleInterval485
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def O : Nat := 3597987318571613237331743459647783371992617253412117620684958772647777606305072060686474526956299303823527
def OD : Nat := 5884623231673881240508512715163180068624809434836806034034399031508128648728047421319999523195938033106944
def P1 : Prog := ⟨J1.a,J1.d⟩
def P2 : Prog := ⟨J2.a,J2.d⟩
def bank : List Prog := [P1,P2]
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
  have H3:=leaf (g:=P2) (by decide +kernel) t getR
  unfold Transfer X Y at H1 H2 H3
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := MinYRec167Gap6CrossCycleInterval485.bridge Converges MinYRecDouble1021Active.inv t H2 H3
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
end MinYRec167Gap6CrossCycleInterval485Active
#print axioms MinYRec167Gap6CrossCycleInterval485.bridge
#print axioms MinYRec167Gap6CrossCycleInterval485Active.admissibleBank
#print axioms MinYRec167Gap6CrossCycleInterval485Active.paid
