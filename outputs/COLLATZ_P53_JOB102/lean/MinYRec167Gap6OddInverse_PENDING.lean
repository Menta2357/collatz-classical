import MinYRec167Gap6Direct_PENDING
namespace MinYRec167Gap6OddInverse
open MinYRec167Gap6Direct WMinReturn911 WMinPhysicalReuseCore WMinNormalizedRegionCore
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def refineT (t : Nat) := 7+256*t
def J : Prog := ⟨79122156944560282207133414177247890354009695867215507361906915761778059199463700256269,2568085741529783893182968927931204452096625403656055356226423154661271066313278384594944⟩
def XJ : Prog := ⟨237366470833680846621400242531743671062029087601646522085720747285334177598391100768809,7704257224589351679548906783793613356289876210968166068679269463983813198939835153784832⟩
def YJ : Prog := ⟨2136298237503127619592602182785693039558261788414818698771486725568007598385519906919283,69338315021304165115940161054142520206608885898713494618113425175854318790458516384063488⟩
def W : Prog := ⟨600833879297754643010419363908476167375761127991667759029480641566002137045927473821051,19501401099741796438858170296477583808108749159013170361344400830709027159816457733017856⟩
def Z : Prog := ⟨600833879297754643010419363908476167375761127991667759029480641566002137045927473821045,19501401099741796438858170296477583808108749159013170361344400830709027159816457733017856⟩
def M : Prog := ⟨84492264276246746673340223049629461037216408623828278613520715220219050522083551006085,2742384529651190124214430197942160223015292850486227082064056366818456944349189368705636⟩
theorem xJoin : run XJ 5=some W := by decide +kernel
theorem yJoin : run YJ 11=some M := by decide +kernel
theorem zJoin : run Z 6=some M := by decide +kernel
theorem bridgeJ (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) (t : Nat)
    (TJ : C (3*J.at t+2) → C (27*J.at t+20)) :
    C (gapW.at (refineT t)) → C (z.at (refineT t)) := by
  have E1 : XJ.at t=3*J.at t+2 := by simp only [XJ,J,Prog.at];omega
  have E2 : YJ.at t=27*J.at t+20 := by simp only [YJ,J,Prog.at];omega
  have E3 : W.at t=gapW.at (refineT t) := by simp only [W,gapW,refineT,Prog.at];omega
  have E4 : Z.at t=z.at (refineT t) := by simp only [Z,z,refineT,Prog.at];omega
  rw [←E1,←E2] at TJ
  rw [←E3,←E4]
  intro H
  exact (runSound C I t 6 Z M zJoin).mpr ((runSound C I t 11 YJ M yJoin).mp (TJ ((runSound C I t 5 XJ W xJoin).mpr H)))
theorem actualWith (C : Nat → Prop) (I : ∀ n,C (F n) ↔ C n) {t : Nat}
    (B : C (gapW.at t) → C (z.at t)) (TA : C (3*A.at t+2) → C (27*A.at t+20)) : C (Rorig.at t) → C (Lorig.at t) := by
  have EA : XA.at t=3*A.at t+2 := by simp only [XA,A,Prog.at];omega
  have EB : YA.at t=27*A.at t+20 := by simp only [YA,A,Prog.at];omega
  rw [←EA,←EB] at TA
  have R0:=runSound C I t 26 s x r0
  have R1:=runSound C I t 26 h y r1
  have R2:=runSound C I t 4 x L r2
  have R3:=runSound C I t 25 YA L r3
  have R4:=runSound C I t 208 XA YB r4
  have R5:=runSound C I t 187 y XB r5
  have R6:=runSound C I t 11 XB gapW r6
  have R7:=runSound C I t 11 YB z r7
  have R8:=runSound C I t 3 s entry r8
  have R9:=runSound C I t 18 Lorig entry r9
  have R10:=runSound C I t 15 Rorig h r10
  intro H
  have W := R6.mp (R5.mp (R1.mp (R10.mp H)))
  have Z := B W
  have X := R4.mpr (R7.mpr Z)
  exact R9.mpr (R8.mp (R0.mpr (R2.mpr (R3.mp (TA X)))))
end MinYRec167Gap6OddInverse
namespace MinYRec167Gap6OddInverseActive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRec167Gap6OddInverse (refineT)
set_option maxHeartbeats 6000000
def J : Prog := ⟨79122156944560282207133414177247890354009695867215507361906915761778059199463700256269,2568085741529783893182968927931204452096625403656055356226423154661271066313278384594944⟩
theorem leafJ (t : Nat) (get : Get (MinYRec167Gap6DirectActive.origin (refineT t))) : Transfer (J.at t) := by
  have down : NewDown (MinYRec167Gap6DirectActive.origin (refineT t)) (J.at t) := by
    have e : MinYRec167Gap6DirectActive.origin (refineT t)=10553278708287322420154656893888814746025254465470722661642288224027388420628342218277067466919+342530153672786036070233252549263419852639166337717675722343790781924538822381723516155006550016*t := by unfold MinYRec167Gap6DirectActive.origin refineT;omega
    rw [e]
    exact AutoRank.sound weights522 ⟨10553278708287322420154656893888814746025254465470722661642288224027388420628342218277067466919,342530153672786036070233252549263419852639166337717675722343790781924538822381723516155006550016,J.a,J.d⟩ (by decide +kernel) t
  exact Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel) down
    (by dsimp [J,Prog.at];omega) (by decide +kernel) get
theorem paid (t : Nat) (get : Get (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT t)))) :
    Transfer (K16Q64.A.at (MinYRec167Gap6DirectActive.v (refineT t))) := by
  let r := refineT t
  have g : Get (MinYRec167Gap6DirectActive.origin r) := MinYRec167Gap6DirectActive.originEq r ▸ get
  have H1:=MinYRec167Gap6DirectActive.leaf r g
  have H2:=leafJ t g
  unfold Transfer X Y at H1 H2
  have EA : MinYRec167Gap6DirectActive.A'.at r=MinYRec167Gap6Direct.A.at r := by rfl
  have EJ : J.at t=MinYRec167Gap6OddInverse.J.at t := by rfl
  rw [EA] at H1
  rw [EJ] at H2
  have B := MinYRec167Gap6OddInverse.bridgeJ Converges MinYRecDouble1021Active.inv t H2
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
end MinYRec167Gap6OddInverseActive
#print axioms MinYRec167Gap6OddInverse.bridgeJ
#print axioms MinYRec167Gap6OddInverseActive.paid
