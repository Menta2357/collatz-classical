import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6R39ShadowSource
open WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
structure Row where
  r : Nat
  j : Nat
  d : Nat
  kw : Nat
  kX : Nat
  kz : Nat
  kY : Nat
  la : Nat
  ld : Nat
  ma : Nat
  md : Nat
deriving DecidableEq
def bank : List Row := [⟨3844752259315912615,29620960370590852270579783809508691682063668038205764859325328391876569721904347415109300855645857144777427,35529615325006905279354610237047642648717008058003845112255361020325258932337935614956820683360593015472128,62,75,11,24,85791084634464852177124132514212343725228560028531488822835195172255894558021403581564285002879277269697,102904301455531963439992866447168218522419143722136443140378363244115503241210542472452004357744699936489,1287083632359548288896838569470157398952508807173490678217897677283168991045252637005727310405125013503,1543825243230464097776979855466349809820336036341476624419340979088372812370917502838583128343216914432⟩]
def refineT (g : Row) (t : Nat) := g.r+4611686018427387904*t
def W (g : Row) : Prog := ⟨MinYRec167Gap6Direct.gapW.a+MinYRec167Gap6Direct.gapW.d*g.r,MinYRec167Gap6Direct.gapW.d*4611686018427387904⟩
def Z (g : Row) : Prog := ⟨MinYRec167Gap6Direct.z.a+MinYRec167Gap6Direct.z.d*g.r,MinYRec167Gap6Direct.z.d*4611686018427387904⟩
def XJ (g : Row) : Prog := ⟨3*g.j+2,3*g.d⟩
def YJ (g : Row) : Prog := ⟨27*g.j+20,27*g.d⟩
def L (g : Row) : Prog := ⟨g.la,g.ld⟩
def M (g : Row) : Prog := ⟨g.ma,g.md⟩
def physicalOK (g : Row) : Prop :=
  run (W g) g.kw=some (L g) ∧ run (XJ g) g.kX=some (L g) ∧
  run (Z g) g.kz=some (M g) ∧ run (YJ g) g.kY=some (M g)
instance (g : Row) : Decidable (physicalOK g) := by unfold physicalOK; infer_instance
theorem physicalBank : bank.all (fun g => decide (physicalOK g))=true := by decide +kernel
theorem bridgeJ (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {g : Row}
    (mem : g∈bank) (t : Nat)
    (TJ : C (3*(g.j+g.d*t)+2) → C (27*(g.j+g.d*t)+20)) :
    C (MinYRec167Gap6Direct.gapW.at (refineT g t)) →
      C (MinYRec167Gap6Direct.z.at (refineT g t)) := by
  have ok : physicalOK g := of_decide_eq_true (List.all_eq_true.mp physicalBank g mem)
  obtain ⟨E0,E1,E2,E3⟩ := ok
  have JW : (W g).at t=MinYRec167Gap6Direct.gapW.at (refineT g t) := by simp only [W,MinYRec167Gap6Direct.gapW,refineT,Prog.at];omega
  have JZ : (Z g).at t=MinYRec167Gap6Direct.z.at (refineT g t) := by simp only [Z,MinYRec167Gap6Direct.z,refineT,Prog.at];omega
  have JX : (XJ g).at t=3*(g.j+g.d*t)+2 := by simp only [XJ,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  have JY : (YJ g).at t=27*(g.j+g.d*t)+20 := by simp only [YJ,Prog.at,Nat.mul_assoc,Nat.mul_add];omega
  rw [←JW,←JZ]
  rw [←JX,←JY] at TJ
  exact fun H => (runSound C I t g.kz (Z g) (M g) E2).mpr
    ((runSound C I t g.kY (YJ g) (M g) E3).mp
      (TJ ((runSound C I t g.kX (XJ g) (L g) E1).mpr
        ((runSound C I t g.kw (W g) (L g) E0).mp H))))
end MinYRec167Gap6R39ShadowSource
namespace MinYRec167Gap6R39ShadowSourceActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6R39ShadowSource
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def J (g : Row) : Prog := ⟨g.j,g.d⟩
def O (g : Row) : Nat := MinYRec167Gap6DirectActive.origin g.r
def OD : Nat := 6170474689775671695647454228814946703638328177943438723943653998862667505968661052858039820034703919003146911744
def admissibleOK (g : Row) : Prop :=
  Q19Exact.checkLeaf (J g) ∧ Q19Exact.separate (J g) ∧
  AutoRank.check weights522 ⟨O g,OD,g.j,g.d⟩=true ∧
  Q19Exact.neq (J g) 167 ∧ Q19Exact.neq (J g) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate g.j g.d
instance (g : Row) : Decidable (admissibleOK g) := by unfold admissibleOK; infer_instance
theorem admissibleBank : bank.all (fun g => decide (admissibleOK g))=true := by decide +kernel
theorem leafJ {g : Row} (mem : g∈bank) (t : Nat) (get : Get (MinYRec167Gap6DirectActive.origin (refineT g t))) : Transfer ((J g).at t) := by
  have good : admissibleOK g := of_decide_eq_true (List.all_eq_true.mp admissibleBank g mem)
  obtain ⟨ok,sep,price,off1,off2,gate⟩ := good
  have down : NewDown (MinYRec167Gap6DirectActive.origin (refineT g t)) ((J g).at t) := by
    have e : MinYRec167Gap6DirectActive.origin (refineT g t)=O g+OD*t := by unfold O OD refineT MinYRec167Gap6DirectActive.origin;omega
    rw [e]
    exact AutoRank.sound weights522 ⟨O g,OD,g.j,g.d⟩ price t
  exact Q19Exact.payExact (p:=J g) (w:=t) ok sep down
    ⟨Q19Exact.notPhase t off1,Q19Exact.notPhase t off2⟩ gate get
theorem paid {g : Row} (mem : g∈bank) (t : Nat) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT g t)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT g t))) := by
  let r := refineT g t
  have getR : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r getR
  have H2:=leafJ mem t getR
  unfold Transfer X Y at H1 H2
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  rw [EA] at H1
  have B := MinYRec167Gap6R39ShadowSource.bridgeJ Converges MinYRecDouble1021Active.inv mem t H2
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
end MinYRec167Gap6R39ShadowSourceActive
#print axioms MinYRec167Gap6R39ShadowSource.physicalBank
#print axioms MinYRec167Gap6R39ShadowSourceActive.admissibleBank
#print axioms MinYRec167Gap6R39ShadowSourceActive.paid
