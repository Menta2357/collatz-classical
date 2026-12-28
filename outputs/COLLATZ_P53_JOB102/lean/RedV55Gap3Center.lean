import Job76RedV52Delta1021
import RedV54DoubleSelector
import RedV47DoubleCylinder
namespace RedV55Gap3Center
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) :=102+128*w
def t (w : Nat) :=111+512*s w
def J : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*102,1107315894432850300690766948340824850432*128⟩
def M : Prog := ⟨6*J.a+4,6*J.d⟩
def N : Prog := ⟨288*J.a+226,288*J.d⟩
def Kp : Prog := ⟨143253614482847748375360500831536511366271,179385174898121748711904245631213625769984⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*65536⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*65536⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*65536⟩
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

def P2 : Prog := ⟨1289282530345629735378244507483828602296445,1614466574083095738407138210680922631929856⟩
def YK : Prog := ⟨17405314159666001427606300851031686131001987,21795298750121792468496365844192455531053056⟩
def U : Prog := ⟨52215942478998004282818902553095058393006053,65385896250365377405489097532577366593159168⟩
theorem ok2 : Q19Exact.checkLeaf P2 := by decide +kernel
theorem sep2 : Q19Exact.separate P2 := by decide +kernel
theorem gate2 : JointGate92V7Last22Guard.AvoidGate P2.a P2.d := by decide +kernel
theorem weight2 : AutoRank.high weights522 P2.a P2.d=1 := by decide +kernel
theorem price2 (w : Nat) : NewDown (Q19Second.org (t w)) (P2.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*O.at w+1) (show 1≤AutoRank.wt weights522 (O.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 P2.a P2.d w
  rw [weight2] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*P2.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [P2,O,Prog.at,t,s,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem paidP2 (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (P2.at w) :=
  Q19Exact.payExact ok2 sep2 (price2 w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq P2 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq P2 1021)⟩ gate2 get

def P3 : Prog := ⟨17405314159666001427606300851031686131002017,21795298750121792468496365844192455531053056⟩
def Q : Prog := ⟨2175664269958250178450787606378960766375251,2724412343765224058562045730524056941381632⟩
def A3 : Prog := ⟨20909960852338006964085377175955607795197313,26183890704263137277674192438430182020124347⟩
def B3 : Prog := ⟨A3.a-3,A3.d⟩
theorem gapLeft (w : Nat) : orbit (X (P3.at w)) 14=A3.at w := by
  have H:=meet_sound (xp P3) 14 A3 0 (by decide +kernel) w
  rw [xp_at] at H
  exact H
theorem gapRight (w : Nat) : orbit (Y (P3.at w)) 14=B3.at w := by
  have H:=meet_sound (yp P3) 14 B3 0 (by decide +kernel) w
  rw [yp_at] at H
  exact H
theorem gapAt (w : Nat) : B3.at w=A3.at w-3 := by dsimp [A3,B3,Prog.at];omega
theorem okQ : Q19Exact.checkLeaf Q := by decide +kernel
theorem sepQ : Q19Exact.separate Q := by decide +kernel
theorem gateQ : JointGate92V7Last22Guard.AvoidGate Q.a Q.d := by decide +kernel
theorem weightQ : AutoRank.high weights522 Q.a Q.d=1 := by decide +kernel
theorem priceQ (w : Nat) : NewDown (Q19Second.org (t w)) (Q.at w) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*O.at w+1) (show 1≤AutoRank.wt weights522 (O.at w) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 Q.a Q.d w
  rw [weightQ] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*Q.at w+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [Q,O,Prog.at,t,s,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad]
  omega
theorem paidQ (w : Nat) (get : Get (Q19Second.org (t w))) : Transfer (Q.at w) :=
  Q19Exact.payExact okQ sepQ (priceQ w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Q 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq Q 1021)⟩ gateQ get

def Guard (w : Nat) : Prop :=
  (∃ n : Nat, orbit (A3.at w) n=orbit (B3.at w) n) ∧
  (∃ n m : Nat, orbit (X (N.at w)) n=orbit (Y (N.at w)) m)
theorem guardEveryHeight (j n : Nat) : ∃ r d : Nat, 0<d ∧ ∀ t : Nat, Guard (r+d*t) := by
  let k:=3*j+2*n+8
  obtain ⟨r,hr,L⟩:=RedV54.doubleSelector j n A3.a A3.d (by decide)
  obtain ⟨m,s,hs,H⟩:=RedV47.evenCylinderMeet 26 2 k r (3*N.a+2) 1824800363140073127359051977856583921 (27*N.a+20) (by decide)
  refine ⟨r+2^k*s,2^(k+m),Nat.pow_pos (by decide),?_⟩
  intro t
  let w:=r+2^k*(s+2^m*t)
  have E:w=r+2^k*s+2^(k+m)*t := by dsimp [w];simp only [Nat.pow_add,Nat.mul_add];ac_rfl
  rw [←E]
  refine ⟨⟨k,?_⟩,⟨26+(k+m),26+(k+m),?_⟩⟩
  · have V:=L (s+2^m*t)
    rw [AdaptiveOddRun.matchOrbit,AdaptiveOddRun.matchOrbit] at V
    rw [gapAt]
    exact V
  · have U1:X (N.at w)=3*N.a+2+2^26*1824800363140073127359051977856583921*w := by dsimp [N,J,Prog.at,X] <;> omega
    have U2:Y (N.at w)=27*N.a+20+3^2*(2^26*1824800363140073127359051977856583921)*w := by dsimp [N,J,Prog.at,Y] <;> omega
    rw [U1,U2];exact H t
theorem paidP3 (w : Nat) (G : Guard w) : Transfer (P3.at w) := by
  obtain ⟨n,E⟩:=G.1
  intro c
  have d:Converges (orbit (X (P3.at w)) (14+n)) := (converges_shift _ _).mpr c
  rw [orbit_add,gapLeft,E,←gapRight,←orbit_add] at d
  exact (converges_shift _ _).mp d
theorem centerPaid (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Converges (U.at w) → Converges (YK.at w) := by
  have H1:=shift_meet U 0 (xp P3) 0 (by decide +kernel) w
  have H2:=shift_meet (yp P3) 13 (xp Q) 10 (by decide +kernel) w
  have H3:=shift_meet (yp Q) 7 (xp RedV45Adaptive.Kp) 10 (by decide +kernel) w
  have H4:=shift_meet (yp RedV45Adaptive.Kp) 0 YK 0 (by decide +kernel) w
  rw [xp_at] at H1
  rw [yp_at,xp_at] at H2 H3
  rw [yp_at] at H4
  have T:t w=RedV45Adaptive.t w := rfl
  rw [T] at get
  exact fun H=>H4 (RedV45Adaptive.paidJ w get (H3 (paidQ w get (H2 (paidP3 w G (H1 H))))))

theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  have H1 := shift_meet (xp M) 8 (xp Kp) 1 (by decide +kernel) w
  have H2 := shift_meet (yp Kp) 0 (xp P2) 0 (by decide +kernel) w
  have H3 := shift_meet (yp P2) 1 U 0 (by decide +kernel) w
  have H4 := shift_meet YK 0 (yp M) 8 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at] at H3 H4
  exact fun H => H4 (centerPaid w G get (H3 (paidP2 w get (H2 (paidJ w get (H1 H))))))

theorem transferN (w : Nat) (G : Guard w) : Transfer (N.at w) := by
  obtain ⟨n,m,E⟩:=G.2
  intro c
  have d:Converges (orbit (X (N.at w)) n):=(converges_shift _ _).mpr c
  rw [E] at d
  exact (converges_shift _ _).mp d
theorem transferJ (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (J.at w) := by
  have H1 := shift_meet (xp J) 1 (xp M) 2 (by decide +kernel) w
  have H2 := shift_meet (yp M) 0 (xp N) 4 (by decide +kernel) w
  have H3 := shift_meet (yp N) 10 (yp J) 5 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (transferN w G (H2 (transferM w G get (H1 H))))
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
#print axioms centerPaid
#print axioms guardEveryHeight
end RedV55Gap3Center
