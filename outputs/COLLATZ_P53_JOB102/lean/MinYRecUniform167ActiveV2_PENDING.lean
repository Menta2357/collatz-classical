import MinYRecUniformReal167
import MinYRecDouble167ActiveV2_PENDING
namespace MinYRecUniform167Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
open MinYRecUniformAdmission (x orig)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 6000000
def pA : Prog := ⟨24019,55296⟩
def pB : Prog := ⟨55293,55296⟩
theorem okA : Q19Exact.checkLeaf pA := by decide +kernel
theorem okB : Q19Exact.checkLeaf pB := by decide +kernel
theorem sepA : Q19Exact.separate pA := by decide +kernel
theorem sepB : Q19Exact.separate pB := by decide +kernel
theorem gateA : AvoidGate pA.a pA.d := by decide +kernel
theorem gateB : AvoidGate pB.a pB.d := by decide +kernel
theorem highA : AutoRank.high weights522 pA.a pA.d=1 := by decide +kernel
theorem highB : AutoRank.high weights522 pB.a pB.d=1 := by decide +kernel
theorem aEq {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) :
    MinYRecUniformAdmission.A n u=pA.at (MinYRecUniformAdmission.A n u/55296) := by
  have H:=MinYRecUniformRankMask.Ares E
  simp only [pA,Prog.at];omega
theorem bEq {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) :
    MinYRecUniformAdmission.B n u=pB.at (MinYRecUniformAdmission.B n u/55296) := by
  have H:=MinYRecUniformRankMask.Bres E
  simp only [pB,Prog.at];omega
theorem lowOrigin (w : Nat) : 1≤AutoRank.wt weights522 (orig w) := AutoRank.baseBound _ _
theorem leafA {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (get : Get (orig w)) :
    Transfer (MinYRecUniformAdmission.A n u) := by
  let j:=MinYRecUniformAdmission.A n u
  change Transfer j
  have J : j=pA.at (j/55296) := aEq E
  have H:=AutoRank.upper weights522 pA.a pA.d (j/55296)
  change AutoRank.wt weights522 (pA.at (j/55296)) ≤ AutoRank.high weights522 pA.a pA.d at H
  rw [←J,highA] at H
  have W : AutoRank.wt weights522 j=1 := Nat.le_antisymm H (AutoRank.baseBound _ _)
  have D:=MinYRecUniformRankMask.Arank E
  rw [MinYRecUniformRankMask.Aweight E,Nat.one_mul] at D
  change 4096*(2*j+1)<729*(2*orig w+1) at D
  have Q : NewDown (orig w) j := by
    change 4096*AutoRank.rank weights522 j<729*AutoRank.rank weights522 (orig w)
    unfold AutoRank.rank
    rw [W,Nat.one_mul]
    apply Nat.lt_of_lt_of_le D
    apply Nat.mul_le_mul_left
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*orig w+1) (lowOrigin w)
  rw [J] at Q ⊢
  exact Q19Exact.payExact (p:=pA) (w:=j/55296) okA sepA Q (by dsimp [pA,Prog.at];omega) gateA get
theorem leafB {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u)) (get : Get (orig w)) :
    Transfer (MinYRecUniformAdmission.B n u) := by
  let j:=MinYRecUniformAdmission.B n u
  change Transfer j
  have J : j=pB.at (j/55296) := bEq E
  have H:=AutoRank.upper weights522 pB.a pB.d (j/55296)
  change AutoRank.wt weights522 (pB.at (j/55296)) ≤ AutoRank.high weights522 pB.a pB.d at H
  rw [←J,highB] at H
  have W : AutoRank.wt weights522 j=1 := Nat.le_antisymm H (AutoRank.baseBound _ _)
  have D:=MinYRecUniformRankMask.Brank E
  rw [MinYRecUniformRankMask.Bweight E,Nat.one_mul] at D
  change 4096*(2*j+1)<729*(2*orig w+1) at D
  have Q : NewDown (orig w) j := by
    change 4096*AutoRank.rank weights522 j<729*AutoRank.rank weights522 (orig w)
    unfold AutoRank.rank
    rw [W,Nat.one_mul]
    apply Nat.lt_of_lt_of_le D
    apply Nat.mul_le_mul_left
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*orig w+1) (lowOrigin w)
  rw [J] at Q ⊢
  exact Q19Exact.payExact (p:=pB) (w:=j/55296) okB sepB Q (by dsimp [pB,Prog.at];omega) gateB get
theorem originEq (w : Nat) : K16Q64.A.at (MinYRecUniformReal167.uorig w)=orig w := by
  simp only [K16Q64.A,Prog.at,MinYRecUniformReal167.uorig,orig];omega
theorem paid {w n u : Nat} (E : x w+2=3*(2^(200+3*n)*u))
    (get : Get (K16Q64.A.at (MinYRecUniformReal167.uorig w))) :
    Transfer (K16Q64.A.at (MinYRecUniformReal167.uorig w)) := by
  let v:=MinYRecUniformReal167.uorig w
  have g : Get (orig w) := originEq w ▸ get
  have H1:=leafA E g
  have H2:=leafB E g
  unfold Transfer X Y at H1 H2
  have P:=MinYRecUniformReal167.actual Converges MinYRecDouble1021Active.inv E H1 H2
  have H : z.at v%128=46 := by simp only [v,MinYRecUniformReal167.uorig,z,Prog.at];omega
  have guard : K16Q64.guard v := by
    let x := z.at v
    change x%128=46 at H
    change ReverseQ64.GoodQ x
    refine ⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul];omega
    · simp only [Nat.pow_zero,Nat.one_mul];unfold ReverseQ64.Terminal;omega
  have C : Converges (3*y.at v-1) → Converges (y.at v) := by
    have Q : MinYRecIngress167Link.Y (MinYRecUniformReal167.uorig w)=y.at v := by
      simp only [v,MinYRecIngress167Link.Y,MinYRecIngress167.Z,K16Q64.y,Prog.at];omega
    rw [Q] at P
    exact P
  obtain ⟨bb,ii,jj,pp⟩:=ExpandedK16.leaves v (RepairDelta.below get)
  exact K16Q64.conditional _ guard C bb ii jj pp
end MinYRecUniform167Active
