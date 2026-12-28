import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6Charge20Endpoints
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 90047376807+1099511627776*t
def W : Prog := ⟨6859570363711708592730410199438093980792645819322409829907962353455608687743448966445664506477851,83757879949569449749185105005769846452926217249429070335250704160610504143387451325877990904037376⟩
def Z : Prog := ⟨6859570363711708592730410199438093980792645819322409829907962353455608687743448966445664506477845,83757879949569449749185105005769846452926217249429070335250704160610504143387451325877990904037376⟩
def J1 : Prog := ⟨3429785181855854296365205099719046990396322909661204914953981176727804343871724483222832253238899,41878939974784724874592552502884923226463108624714535167625352080305252071693725662938995452018688⟩
def J2 : Prog := ⟨381087242428428255151689455524338554488480323295689434994886797414200482652413831469203583693215,4653215552753858319399172500320547025162567624968281685291705786700583563521525073659888383557632⟩
def X1 : Prog := ⟨3*J1.a+2,3*J1.d⟩
def Y1 : Prog := ⟨27*J1.a+20,27*J1.d⟩
def X2 : Prog := ⟨3*J2.a+2,3*J2.d⟩
def Y2 : Prog := ⟨27*J2.a+20,27*J2.d⟩
def T0 : Prog := ⟨65259454300081093557828506932488503636886319486615074269099240336047655050744481958124148373644,796841966627624308016343966107338880487700357960183487923724885217277472703906548983154097132003⟩
theorem l0 : run W 40=some T0 := by decide +kernel
theorem r0 : run X1 39=some T0 := by decide +kernel
def T1 : Prog := ⟨72428721858289125089431642031661274100272347268790419944447625102257771027546450737652190347257,884381363357685763521128523138589321946890390341556759040275602933148680775681545735914019028992⟩
theorem l1 : run Y1 23=some T1 := by decide +kernel
theorem r1 : run X2 23=some T1 := by decide +kernel
def T2 : Prog := ⟨67825341731036181153706448505186231987817909102186913601384881668689490198635176548107766726649,828172396962295584678221863460370796226443310205536462055091191041192728956833930346205720608768⟩
theorem l2 : run Z 13=some T2 := by decide +kernel
theorem r2 : run Y2 12=some T2 := by decide +kernel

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
  have A1 := (runSound C I t 39 X1 T0 r0).mpr ((runSound C I t 40 W T0 l0).mp H)
  have A2 := (runSound C I t 23 X2 T1 r1).mpr ((runSound C I t 23 Y1 T1 l1).mp (H1 A1))
  exact (runSound C I t 13 Z T2 l2).mpr ((runSound C I t 12 Y2 T2 r2).mp (H2 A2))
end MinYRec167Gap6Charge20Endpoints
namespace MinYRec167Gap6Charge20EndpointsActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6Charge20Endpoints
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def O : Nat := 120484147718112919707485310530283890213916937736846893519338314488518560007250963931927681132401125271719
def OD : Nat := 1471155807918470310127128178790795017156202358709201508508599757877032162182011855329999880798984508276736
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
  have B := MinYRec167Gap6Charge20Endpoints.bridge Converges MinYRecDouble1021Active.inv t H2 H3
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
end MinYRec167Gap6Charge20EndpointsActive
#print axioms MinYRec167Gap6Charge20Endpoints.bridge
#print axioms MinYRec167Gap6Charge20EndpointsActive.admissibleBank
#print axioms MinYRec167Gap6Charge20EndpointsActive.paid
