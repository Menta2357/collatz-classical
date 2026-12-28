import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6Shadow17Bridge
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 57556688323586420135+147573952589676412928*t
def W : Prog := ⟨4384515878793296983165525124575262253942188497035785826984157071707633200933095726187201072928733758749979,11241792348927966123545794645315855681820615830852779117549547822837288959060049940669931544344562633801728⟩
def Z : Prog := ⟨4384515878793296983165525124575262253942188497035785826984157071707633200933095726187201072928733758749973,11241792348927966123545794645315855681820615830852779117549547822837288959060049940669931544344562633801728⟩
def J1 : Prog := ⟨263665381476029109076319341812396735531204200854490696699276493237319607246998573734619894564054703800273,676031641826364407526879598601077119463491470160292612502046286322876167786826927273653116466244005920768⟩
def X1 : Prog := ⟨3*J1.a+2,3*J1.d⟩
def Y1 : Prog := ⟨27*J1.a+20,27*J1.d⟩
def J2 : Prog := ⟨51381045454608949021470997553616354538385021449638115159970590684073826573434715541256262573383598735315,131739754088999603010302280999795183771335341767806005283783763548874479988984960242225760285287843364864⟩
def X2 : Prog := ⟨3*J2.a+2,3*J2.d⟩
def Y2 : Prog := ⟨27*J2.a+20,27*J2.d⟩
def J3 : Prog := ⟨31927070292510834565415094951573820786039473926859695550803746427936827717372373501267156612828610623715257811,81860233708815909763633021986157768662643986565640859138636351790829396580106603656860514854462806307647782912⟩
def X3 : Prog := ⟨3*J3.a+2,3*J3.d⟩
def Y3 : Prog := ⟨27*J3.a+20,27*J3.d⟩
def T0 : Prog := ⟨41712687303824917646839583372664327300835039588308098501252726469185328490247821235359788007203966812153,106950318335811556659525873997436028665122673990202542212237791390923768731900353728839653190948758749184⟩
theorem l0 : run W 40=some T0 := by decide +kernel
theorem r0 : run X1 9=some T0 := by decide +kernel
def T1 : Prog := ⟨40134662669777724060225786504134245007598303620111649741767591241188405442529525941083016893981139722228,102904301455531963439992866447168218522419143722136443140378363244115503241210542472452004357744699936489⟩
theorem l1 : run Y1 36=some T1 := by decide +kernel
theorem r1 : run X2 59=some T1 := by decide +kernel
def T2 : Prog := ⟨42281784541000400656040334753326612024465702579212272978981495299358978573199829798013384052918402341113,108409469846157130208387546545164872188227575279287775489452102841537320287036620876328037512685774418688⟩
theorem l2 : run Y2 51=some T2 := by decide +kernel
theorem r2 : run X3 75=some T2 := by decide +kernel
def T3 : Prog := ⟨43352757102326300736866154185863799141762361848132159666225185889687291171335541237934971546292411432953,111155417512593415039942549593577186307064194616586316958192550494362842490706060204377985240711617839104⟩
theorem l3 : run Z 13=some T3 := by decide +kernel
theorem r3 : run Y3 29=some T3 := by decide +kernel
theorem bridge (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat)
    (H1 : C (3*J1.at t+2) → C (27*J1.at t+20))
    (H2 : C (3*J2.at t+2) → C (27*J2.at t+20))
    (H3 : C (3*J3.at t+2) → C (27*J3.at t+20)) :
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
  have EX3 : X3.at t=3*J3.at t+2 := by simp only [X3,J3,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  have EY3 : Y3.at t=27*J3.at t+20 := by simp only [Y3,J3,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  rw [←EX3,←EY3] at H3
  rw [←EW,←EZ]
  intro H
  have A1 := (runSound C I t 9 X1 T0 r0).mpr ((runSound C I t 40 W T0 l0).mp H)
  have A2 := (runSound C I t 59 X2 T1 r1).mpr ((runSound C I t 36 Y1 T1 l1).mp (H1 A1))
  have A3 := (runSound C I t 75 X3 T2 r2).mpr ((runSound C I t 51 Y2 T2 l2).mp (H2 A2))
  exact (runSound C I t 13 Z T3 l3).mpr ((runSound C I t 29 Y3 T3 r3).mp (H3 A3))
end MinYRec167Gap6Shadow17Bridge
namespace MinYRec167Gap6Shadow17BridgeActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6Shadow17Bridge
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def O : Nat := 77011333188963696032903692428120989063253244655053939831105344870605529229437912150173698682052165076371087861927
def OD : Nat := 197455190072821494260718535322078294516426501694190039166196927963605360190997153691457274241110525408100701175808
def P1 : Prog := ⟨J1.a,J1.d⟩
def P2 : Prog := ⟨J2.a,J2.d⟩
def P3 : Prog := ⟨J3.a,J3.d⟩
def bank : List Prog := [P1,P2,P3]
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
  have H4:=leaf (g:=P3) (by decide +kernel) t getR
  unfold Transfer X Y at H1 H2 H3 H4
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := MinYRec167Gap6Shadow17Bridge.bridge Converges MinYRecDouble1021Active.inv t H2 H3 H4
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
end MinYRec167Gap6Shadow17BridgeActive
#print axioms MinYRec167Gap6Shadow17Bridge.bridge
#print axioms MinYRec167Gap6Shadow17BridgeActive.admissibleBank
#print axioms MinYRec167Gap6Shadow17BridgeActive.paid
