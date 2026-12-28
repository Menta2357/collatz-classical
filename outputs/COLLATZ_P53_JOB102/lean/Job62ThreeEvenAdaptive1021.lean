import Job61RedV41Delta1021
import ThreeEvenSource
namespace ThreeEvenAdaptive1021
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) := 7+8*w
def t (w : Nat) := Gap54Normalize1021.t (s w)
def v (w : Nat) := Gap54Normalize1021.W.at (s w)
def Jp : Prog := ⟨94725828794442700671817167155253202122237,100904160880193483650446138167557664495616⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*16384⟩
theorem orgAt (w : Nat) : O.at w=Q19Second.org (t w) := by
  dsimp [O,t,s,Gap54Normalize1021.t,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at]
  omega
theorem vDiv (w : Nat) : v w%243=0 := by dsimp [v,s,Gap54Normalize1021.W,Prog.at];omega
theorem vPositive (w : Nat) : 0<v w/243 := by dsimp [v,s,Gap54Normalize1021.W,Prog.at];omega
theorem JAt (w : Nat) : Jp.at w=ThreeEvenSource.J (v w/243) := by
  dsimp [Jp,ThreeEvenSource.J,v,s,Gap54Normalize1021.W,Prog.at];omega
theorem ok : Q19Exact.checkLeaf Jp := by decide +kernel
theorem sep : Q19Exact.separate Jp := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate Jp.a Jp.d := by decide +kernel
theorem weight : AutoRank.high weights522 Jp.a Jp.d=1 := by decide +kernel
theorem price (w : Nat) : NewDown (Q19Second.org (t w)) (Jp.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*O.at w+1) (show 1≤AutoRank.wt weights522 (O.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 Jp.a Jp.d w
  rw [weight] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*Jp.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [Jp,O,Prog.at,t,s,Gap54Normalize1021.t,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem paidJ (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Jp.at w) :=
  Q19Exact.payExact ok sep (price w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Jp 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Jp 1021)⟩ gate get
theorem adj (x : Nat) (hx:x%8=4) : orbit x 3=orbit (x+1) 3 := by
  have E : x=8*(x/8)+4 := by omega
  rw [E,show 8*(x/8)+4+1=8*(x/8)+5 by omega]
  have H := meet_sound ⟨4,8⟩ 3 ⟨5,8⟩ 3 (by decide +kernel) (x/8)
  dsimp only [Prog.at] at H
  rw [show 8*(x/8)+4=4+8*(x/8) by omega,show 8*(x/8)+5=5+8*(x/8) by omega]
  exact H
def GuardEven (w : Nat) : Prop := ∃ r u : Nat, v w=2+2^(10+2*r)*u ∧ (729*3^r*u+1)%8=4
theorem bridgeEven (w r u : Nat) (H:v w=2+2^(10+2*r)*u)
    (G:(729*3^r*u+1)%8=4) (get:Get (Q19Second.org (t w))) :
    Converges (Gap54Normalize1021.L.at (s w)) → Converges (Gap54Normalize1021.R.at (s w)) := by
  let a := v w/243
  have ha : 0<a := vPositive w
  have AV : 243*a=v w := by have := vDiv w; change 243*(v w/243)=v w;omega
  have AL : Gap54Normalize1021.L.at (s w)=27*(243*a)-1 := by
    rw [AV]
    dsimp [v,Gap54Normalize1021.L,Gap54Normalize1021.W,Prog.at]
    omega
  have AR : Gap54Normalize1021.R.at (s w)=27*(243*a)-55 := by
    rw [AV]
    dsimp [v,Gap54Normalize1021.R,Gap54Normalize1021.W,Prog.at]
    omega
  have JJ : Jp.at w=ThreeEvenSource.J a := JAt w
  have norm := ThreeEvenSource.leftEvenPair a r u ha (AV.trans H)
  have R := ThreeEvenSource.rightV a ha
  have E := adj (729*3^r*u+1) G
  intro hl
  have Lreach := (converges_shift _ (10+2*r)).mpr hl
  rw [AL,norm.2] at Lreach
  have Lmeet := (converges_shift _ 3).mpr Lreach
  have Xmeet : Converges (orbit (729*3^r*u+1) 3) := by
    rw [E,show 729*3^r*u+1+1=729*3^r*u+2 by omega]
    exact Lmeet
  have Xreach := (converges_shift _ 3).mp Xmeet
  rw [←norm.1] at Xreach
  have Xconv := (converges_shift _ (18+2*r)).mp Xreach
  have XJ : Converges (X (Jp.at w)) := by rw [JJ]; exact Xconv
  have YJ := paidJ w get XJ
  rw [JJ] at YJ
  have Yreach := (converges_shift _ 8).mpr YJ
  rw [AR,←R]
  exact Yreach
theorem paidEven (w : Nat) (guard:GuardEven w) (get:Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  obtain ⟨r,u,H,G⟩:=guard
  apply Gap54Normalize1021.paid (s w) _ get
  rw [←Gap54Normalize1021.diff54]
  exact bridgeEven w r u H G get
#print axioms paidEven
end ThreeEvenAdaptive1021
