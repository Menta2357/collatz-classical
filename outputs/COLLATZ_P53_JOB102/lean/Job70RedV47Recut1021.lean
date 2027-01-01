import Job69RedRecutDelta1021
import RedV47Cylinder
namespace RedV47Recut
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) :=2918+9007199254740992*w
def t (w : Nat) :=111+512*s w
def J : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*2918,1107315894432850300690766948340824850432*9007199254740992⟩
def M : Prog := ⟨6*J.a+4,6*J.d⟩
def N : Prog := ⟨288*J.a+226,288*J.d⟩
def Kp : Prog := ⟨2308273235540706761782773595860242932011,7124578846599324640248038657879948473833934384141824⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*4611686018427387904⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*4611686018427387904⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*4611686018427387904⟩
theorem orgAt (w : Nat) : O.at w=Q19Second.org (t w) := by
  dsimp [O,t,s,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at]
  omega
theorem zAt (w : Nat) : Z.at w=Q19Second.z.at (t w) := by
  dsimp [Z,t,s,Q19Second.z,Prog.at];omega
theorem vAt (w : Nat) : V.at w=Q19Second.highZ.at (t w) := by
  dsimp [V,t,s,Q19Second.highZ, Q19Second.z,Prog.at];omega
theorem ok : Q19Exact.checkLeaf Kp := by decide +kernel
theorem sep : Q19Exact.separate Kp := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate Kp.a Kp.d := by decide +kernel
theorem weight : AutoRank.high weights522 Kp.a Kp.d=1 := by decide +kernel
theorem price (w : Nat) : NewDown (Q19Second.org (t w)) (Kp.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*O.at w+1) (show 1≤AutoRank.wt weights522 (O.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 Kp.a Kp.d w
  rw [weight] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*Kp.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [Kp,O,Prog.at,t,s,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem paidJ (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Kp.at w) :=
  Q19Exact.payExact ok sep (price w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Kp 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Kp 1021)⟩ gate get

def Left47 : Prog := ⟨29579259176528470828235893676638777103374,91297581665113611259115979754590511595360241199911147⟩
def Right47 : Prog := ⟨88737777529585412484707681029916331310136,273892744995340833777347939263771534786080723599733441⟩
def Guard (w : Nat) : Prop := ∃ n : Nat, orbit (Left47.at w) n=orbit (Right47.at w) n
theorem guardDense (k r : Nat) : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat, Guard (r+2^k*(s+2^n*t)) := by
  obtain ⟨n,s,hs,H⟩:=RedV47.cylinderMeet 1 k r Left47.a Left47.d Right47.a (by decide)
  refine ⟨n,s,hs,?_⟩
  intro t
  refine ⟨k+n,?_⟩
  simpa only [Left47,Right47,Prog.at, Nat.pow_one,show 3*91297581665113611259115979754590511595360241199911147=273892744995340833777347939263771534786080723599733441 by decide] using H t
theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  obtain ⟨n,G⟩:=G
  have H1 := shift_meet (xp M) 59 (xp Kp) 0 (by decide +kernel) w
  have H2 := shift_meet (yp Kp) 9 Right47 0 (by decide +kernel) w
  have H3 := shift_meet Left47 0 (yp M) 68 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at] at H2 H3
  intro c
  have d:Converges (Right47.at w):=H2 (paidJ w get (H1 c))
  have E:Converges (orbit (Right47.at w) n):=(converges_shift _ _).mpr d
  rw [←G] at E
  exact H3 ((converges_shift _ _).mp E)
theorem transferN (w : Nat) : Transfer (N.at w) := by
  have H := shift_meet (xp N) 29 (yp N) 29 (by decide +kernel) w
  rw [xp_at,yp_at] at H
  exact H
theorem transferJ (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (J.at w) := by
  have H1 := shift_meet (xp J) 1 (xp M) 2 (by decide +kernel) w
  have H2 := shift_meet (yp M) 0 (xp N) 4 (by decide +kernel) w
  have H3 := shift_meet (yp N) 10 (yp J) 5 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (transferN w (H2 (transferM w G get (H1 H))))
theorem bridge (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) :
    Converges (Q19Second.z.at (t w)) → Converges (Q19Second.highZ.at (t w)) := by
  have H1 := shift_meet Z 1 (xp J) 6 (by decide +kernel) w
  have H2 := shift_meet (yp J) 5 V 0 (by decide +kernel) w
  rw [zAt,xp_at] at H1
  rw [yp_at,vAt] at H2
  exact fun h => H2 (transferJ w G get (H1 h))
theorem paid (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t w)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t w)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge w G get (L h)))
#print axioms paid
#print axioms transferM
end RedV47Recut
