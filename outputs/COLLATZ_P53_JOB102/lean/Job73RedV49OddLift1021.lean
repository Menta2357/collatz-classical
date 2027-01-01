import Job72RedV48Delta1021
import RedV47DoubleCylinder
namespace RedV49OddLift
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) :=5350+134217728*w
def t (w : Nat) :=111+512*s w
def J : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*5350,1107315894432850300690766948340824850432*134217728⟩
def M : Prog := ⟨6*J.a+4,6*J.d⟩
def N : Prog := ⟨288*J.a+226,288*J.d⟩
def Kp : Prog := ⟨1603197480069033157249112207741591412041449,40218456121748178858507559585428759582910996992⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*68719476736⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*68719476736⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*68719476736⟩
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

def P2 : Prog := ⟨151126052036787033914393684659193264937448167288275,3791208861202072374098185564624150135450191112414691328⟩
def U : Prog := ⟨7668043848048303451094628967149591734460475133483,192363628858181765286697043762758608793516228371829248⟩
def Guard (w : Nat) : Prop :=
  (∃ n : Nat, orbit (Y (Kp.at w)) n=orbit (U.at w) n) ∧
  (∃ n m : Nat, orbit (X (P2.at w)) n=orbit (Y (P2.at w)) m)
theorem guardDense (k r : Nat) : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat, Guard (r+2^k*(s+2^n*t)) := by
  obtain ⟨n,s,hs,H⟩:=RedV47.doubleCylinderMeet 9 11 (27*Kp.a+20) 2120895147045314119491609587512844743630072107 U.a
    45 2 (3*P2.a+2) 323257909929174534292273980721360271853387 (27*P2.a+20) k r (by decide) (by decide)
  refine ⟨n,s,hs,?_⟩
  intro t
  let w:=r+2^k*(s+2^n*t)
  change Guard w
  obtain ⟨⟨a,E⟩,⟨b,F⟩⟩:=H t
  refine ⟨⟨a,?_⟩,⟨b,b,?_⟩⟩
  · have L:Y (Kp.at w)=27*Kp.a+20+2^9*2120895147045314119491609587512844743630072107*w := by dsimp [Kp,Prog.at,Y];omega
    have R:U.at w=U.a+3^11*(2^9*2120895147045314119491609587512844743630072107)*w := by dsimp [U,Prog.at]
    rw [L,R];exact E
  · have L:X (P2.at w)=3*P2.a+2+2^45*323257909929174534292273980721360271853387*w := by dsimp [P2,Prog.at,X];omega
    have R:Y (P2.at w)=27*P2.a+20+3^2*(2^45*323257909929174534292273980721360271853387)*w := by dsimp [P2,Prog.at,Y];omega
    rw [L,R];exact F
theorem paidP2 (w : Nat) (G : Guard w) : Transfer (P2.at w) := by
  obtain ⟨n,m,E⟩:=G.2
  intro c
  have d:Converges (orbit (X (P2.at w)) n):=(converges_shift _ _).mpr c
  rw [E] at d
  exact (converges_shift _ _).mp d
theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  have H1 := shift_meet (xp M) 36 (xp Kp) 3 (by decide +kernel) w
  have H2 := shift_meet U 0 (xp P2) 36 (by decide +kernel) w
  obtain ⟨n,E⟩:=G.1
  have Hc : Converges (Y (Kp.at w)) → Converges (U.at w) := by
    intro h
    have c:Converges (orbit (Y (Kp.at w)) n):=(converges_shift _ _).mpr h
    rw [E] at c
    exact (converges_shift _ _).mp c
  have H3 := shift_meet (yp P2) 28 (yp M) 25 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (paidP2 w G (H2 (Hc (paidJ w get (H1 H)))))
theorem transferN (w : Nat) : Transfer (N.at w) := by
  have H := shift_meet (xp N) 28 (yp N) 28 (by decide +kernel) w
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
end RedV49OddLift
