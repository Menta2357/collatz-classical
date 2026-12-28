import MinYRecDoubleReverseReal
import MinYRecDouble1021Active_PENDING
import RepairDelta
namespace MinYRecDouble167Active
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
def origin (w : Nat) := 258599854755619041626301304152996667658144865038938451202566999077457071279013329293408250023+5352033651137281813597394571082240935197486974026838683161621730967570919099714429939921977344*w
def jA : Prog := ⟨64213122521900501414677606068043697414827052784117806309103465927669683668995979345117,1328967461743499832627609568713613048151523537242338691144806466449262374071326472142848⟩
def jB : Prog := ⟨263016949849704453794519474454706984611131608203746534642087796439735024308207531400860627,5443450723301375314442688793450959045228640408544619278929127286576178684196153229897105408⟩
theorem origin_at (w : Nat) : A.at (MinYRecDoubleReverseReal.u w)=origin w := by
  simp only [A,Prog.at,MinYRecDoubleReverseReal.u,origin,Nat.mul_add,Nat.mul_assoc]
  omega
theorem leafA (w : Nat) (get : Get (origin w)) : Transfer (jA.at w) := by
  have down : NewDown (origin w) (jA.at w) := by
    exact AutoRank.sound weights522 ⟨258599854755619041626301304152996667658144865038938451202566999077457071279013329293408250023,5352033651137281813597394571082240935197486974026838683161621730967570919099714429939921977344,jA.a,jA.d⟩ (by decide +kernel) w
  exact Q19Exact.payExact (p:=jA) (w:=w) (by decide +kernel) (by decide +kernel) down
    (by dsimp [jA,Prog.at];omega) (by decide +kernel) get
theorem leafB (w : Nat) (get : Get (origin w)) : Transfer (jB.at w) := by
  have down : NewDown (origin w) (jB.at w) := by
    exact AutoRank.sound weights522 ⟨258599854755619041626301304152996667658144865038938451202566999077457071279013329293408250023,5352033651137281813597394571082240935197486974026838683161621730967570919099714429939921977344,jB.a,jB.d⟩ (by decide +kernel) w
  exact Q19Exact.payExact (p:=jB) (w:=w) (by decide +kernel) (by decide +kernel) down
    (by dsimp [jB,Prog.at];omega) (by decide +kernel) get
theorem paid (w : Nat) (get : Get (A.at (MinYRecDoubleReverseReal.u w))) :
    Transfer (A.at (MinYRecDoubleReverseReal.u w)) := by
  let u := MinYRecDoubleReverseReal.u w
  change Get (A.at u) at get
  have g : Get (origin w) := origin_at w ▸ get
  have H1 := leafA w g
  have H2 := leafB w g
  have E1 : jA.at w=MinYRecDoubleReverse.jA.at w := by rfl
  have E2 : jB.at w=MinYRecDoubleReverse.jB.at w := by rfl
  unfold Transfer X Y at H1 H2
  rw [E1] at H1
  rw [E2] at H2
  have P := MinYRecDoubleReverseReal.actual Converges MinYRecDouble1021Active.inv w H1 H2
  have H : z.at u%128=46 := by
    simp only [u,MinYRecDoubleReverseReal.u,z,Prog.at]
    omega
  have guard : K16Q64.guard u := by
    let x := z.at u
    change x%128=46 at H
    change ReverseQ64.GoodQ x
    refine ⟨11+32*(x/128),0,34+96*(x/128),by omega,?_,?_⟩
    · simp only [Nat.pow_zero,Nat.one_mul]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]; unfold ReverseQ64.Terminal; omega
  have C : Converges (3*y.at u-1) → Converges (y.at u) := by
    have E : MinYRecIngress167Link.Y (MinYRecDoubleReverseReal.u w)=y.at u := by
      simp only [u,MinYRecIngress167Link.Y,MinYRecIngress167.Z,K16Q64.y,Prog.at]
      omega
    rw [E] at P
    exact P
  obtain ⟨bb,ii,jj,pp⟩:=ExpandedK16.leaves u (RepairDelta.below get)
  exact K16Q64.conditional _ guard C bb ii jj pp
#print axioms paid
end MinYRecDouble167Active

