import MinYRec167Gap6OddInverse_PENDING
namespace MinYRec167Gap6R39Adjacent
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
def bank : List Row := [⟨4916263,2600749619642071002021042847668100608507387556975429110648000493636677515330883870066426075,4437652161363466567420170307465121293222968697517663655559259211254676402589345048580063232,23,19,7,3,292914703922738362499886625503451677001481490806278445348079263970856038289591525351624286,499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161,26332589898875968895463058832639518661137299014376219745311004998071359842725199184422564017,44931228133805098995129224363084353093882558062366344512537499513953598576217118616873140224⟩]
def refineT (g : Row) (t : Nat) := g.r+8388608*t
def W (g : Row) : Prog := ⟨MinYRec167Gap6Direct.gapW.a+MinYRec167Gap6Direct.gapW.d*g.r,MinYRec167Gap6Direct.gapW.d*8388608⟩
def Z (g : Row) : Prog := ⟨MinYRec167Gap6Direct.z.a+MinYRec167Gap6Direct.z.d*g.r,MinYRec167Gap6Direct.z.d*8388608⟩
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
end MinYRec167Gap6R39Adjacent
namespace MinYRec167Gap6R39AdjacentActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6R39Adjacent
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def J (g : Row) : Prog := ⟨g.j,g.d⟩
def O (g : Row) : Nat := MinYRec167Gap6DirectActive.origin g.r
def OD : Nat := 11224028075549852829949403219534263741731280202554332798069761336342103288131804316177367254630924288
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
  have B := MinYRec167Gap6R39Adjacent.bridgeJ Converges MinYRecDouble1021Active.inv mem t H2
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
end MinYRec167Gap6R39AdjacentActive
#print axioms MinYRec167Gap6R39Adjacent.physicalBank
#print axioms MinYRec167Gap6R39AdjacentActive.admissibleBank
#print axioms MinYRec167Gap6R39AdjacentActive.paid
