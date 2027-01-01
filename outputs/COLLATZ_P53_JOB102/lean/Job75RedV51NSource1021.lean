import Job74RedV50Delta1021
import RedV47EvenCylinder
namespace RedV51RedNSource
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) :=41574+1048576*w
def t (w : Nat) :=111+512*s w
def J : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*41574,1107315894432850300690766948340824850432*1048576⟩
def M : Prog := ⟨6*J.a+4,6*J.d⟩
def N : Prog := ⟨288*J.a+226,288*J.d⟩
def Kp : Prog := ⟨177176886438199885102719244317236137131572619,4468717346860908762056395509492084398101221888⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*536870912⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*536870912⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*536870912⟩
theorem orgAt (w : Nat) : O.at w=Q19Second.org (t w) := by
  dsimp [O,t,s,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at]
  omega
theorem zAt (w : Nat) : Z.at w=Q19Second.z.at (t w) := by
  dsimp [Z,t,s,Q19Second.z,Prog.at] <;> omega
theorem vAt (w : Nat) : V.at w=Q19Second.highZ.at (t w) := by
  dsimp [V,t,s,Q19Second.highZ, Q19Second.z,Prog.at] <;> omega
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

def Korig : Prog := ⟨262188226266634324489645512384051380673784893,6612855087444360144515638110949059100384690176⟩
def Kplus : Prog := ⟨Korig.a+2,Korig.d⟩
def Guard (w : Nat) : Prop := ∃ n : Nat, orbit (Korig.at w+2) n=orbit (X (Korig.at w)) n
theorem guardDense (k r : Nat) : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat, Guard (r+2^k*(s+2^n*t)) := by
  obtain ⟨n,s,hs,H⟩:=RedV47.evenCylinderMeet 27 1 k r (Korig.a+2) 49269609804781974438694403402127765867 (3*Korig.a+2) (by decide)
  refine ⟨n,s,hs,?_⟩
  intro t
  let w:=r+2^k*(s+2^n*t)
  change Guard w
  refine ⟨27+(k+n),?_⟩
  have E1:Korig.at w+2=Korig.a+2+2^27*49269609804781974438694403402127765867*w := by dsimp [Korig,Prog.at];omega
  have E2:X (Korig.at w)=3*Korig.a+2+3^1*(2^27*49269609804781974438694403402127765867)*w := by dsimp [Korig,Prog.at,X];omega
  rw [E1,E2];exact H t
theorem paidK (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Korig.at w) := by
  have E:Korig.at w=RedV45Adaptive.Kp.at (324+8192*w) := by dsimp [Korig,RedV45Adaptive.Kp,Prog.at];omega
  have T:t w=RedV45Adaptive.t (324+8192*w) := by dsimp [t,s,RedV45Adaptive.t,RedV45Adaptive.s];omega
  rw [E]
  rw [T] at get
  exact RedV45Adaptive.paidJ _ get
theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  obtain ⟨n,E⟩:=G
  have H1 := shift_meet (xp M) 8 Kplus 0 (by decide +kernel) w
  have H2 := shift_meet (yp Korig) 0 (yp M) 8 (by decide +kernel) w
  rw [xp_at] at H1
  have H3:Kplus.at w=Korig.at w+2 := by dsimp [Kplus,Korig,Prog.at];omega
  rw [H3] at H1
  rw [yp_at,yp_at] at H2
  intro c
  have d:Converges (orbit (Korig.at w+2) n):=(converges_shift _ _).mpr (H1 c)
  rw [E] at d
  exact H2 (paidK w get ((converges_shift _ _).mp d))
theorem transferN (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (N.at w) := by
  have H1:=shift_meet (xp N) 30 (xp Kp) 0 (by decide +kernel) w
  have H2:=shift_meet (yp Kp) 0 (yp N) 30 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,yp_at] at H2
  exact fun H=>H2 (paidJ w get (H1 H))
theorem transferJ (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (J.at w) := by
  have H1 := shift_meet (xp J) 1 (xp M) 2 (by decide +kernel) w
  have H2 := shift_meet (yp M) 0 (xp N) 4 (by decide +kernel) w
  have H3 := shift_meet (yp N) 10 (yp J) 5 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (transferN w get (H2 (transferM w G get (H1 H))))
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
end RedV51RedNSource
