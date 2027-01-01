import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6Charge20Shadow997
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 99155111+268435456*t
def W : Prog := ⟨7553373468765958200261719248688682877857960602994969571936593577084703994792861606196965014555,20448701159562853942672144776799278919171439758161394124817066445461548863131701983856931373056⟩
def Z : Prog := ⟨7553373468765958200261719248688682877857960602994969571936593577084703994792861606196965014549,20448701159562853942672144776799278919171439758161394124817066445461548863131701983856931373056⟩
def J1 : Prog := ⟨1792450930576296721351169704522802675116684010281032818340422108624592842514321650689318846227,4852572638450950691473956231213110134139316270735565207354049947506988646231448810622299144192⟩
def J2 : Prog := ⟨354064381348404290637268089782282009899591903265389198684527823925845499755915387790482735059,958532866854508778562756786412466199336161238663815349600799989631010102959298530493293658112⟩
def X1 : Prog := ⟨3*J1.a+2,3*J1.d⟩
def Y1 : Prog := ⟨27*J1.a+20,27*J1.d⟩
def X2 : Prog := ⟨3*J2.a+2,3*J2.d⟩
def Y2 : Prog := ⟨27*J2.a+20,27*J2.d⟩
def T0 : Prog := ⟨53169625992436536045939238061406378180341090636998410016689767138156257413449726698914121049,143942279192331667239767012229588105785626691136321087083378190581567168095000251584621422368⟩
theorem l0 : run W 23=some T0 := by decide +kernel
theorem r0 : run X1 13=some T0 := by decide +kernel
def T1 : Prog := ⟨59815829241491103051681642819082175452883726966623211268775988030425789590130942536278386181,161935064091373125644737888758286619008830027528361222968800464404263064106875283032699100164⟩
theorem l1 : run Y1 16=some T1 := by decide +kernel
theorem r1 : run X2 20=some T1 := by decide +kernel
def T2 : Prog := ⟨56014091580509272542224053266337583597396375321282275573138190894518526328572551584041213945,151642894951592209108561132225409691691853633460486412729814060859593395194732775331946848256⟩
theorem l2 : run Z 15=some T2 := by decide +kernel
theorem r2 : run Y2 9=some T2 := by decide +kernel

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
  have A1 := (runSound C I t 13 X1 T0 r0).mpr ((runSound C I t 23 W T0 l0).mp H)
  have A2 := (runSound C I t 20 X2 T1 r1).mpr ((runSound C I t 16 Y1 T1 l1).mp (H1 A1))
  exact (runSound C I t 15 Z T2 l2).mpr ((runSound C I t 9 Y2 T2 r2).mp (H2 A2))
end MinYRec167Gap6Charge20Shadow997
namespace MinYRec167Gap6Charge20Shadow997Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6Charge20Shadow997
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def O : Nat := 132670373875782932413461988360830642009455766387323587575751074527975602805065363296090637630924957863
def OD : Nat := 359168898417595290558380903025096439735400966481738649538232362762947305220217738117675752148189577216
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
  have B := MinYRec167Gap6Charge20Shadow997.bridge Converges MinYRecDouble1021Active.inv t H2 H3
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
end MinYRec167Gap6Charge20Shadow997Active
#print axioms MinYRec167Gap6Charge20Shadow997.bridge
#print axioms MinYRec167Gap6Charge20Shadow997Active.admissibleBank
#print axioms MinYRec167Gap6Charge20Shadow997Active.paid
