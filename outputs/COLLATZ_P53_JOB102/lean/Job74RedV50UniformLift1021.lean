import Job73RedV49Delta1021
import RedV48Network
namespace RedV50UniformLift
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

def P2 : Prog := ⟨28840761995513579635284866403826411956940704427475,36115005917562798869248071603263128100234254614528⟩
def U : Prog := ⟨6166598374884706309792346753715420206097217982179,7721943575375650340833451440402321839918911422464⟩
def centerPair : RedV48.AffPair := ⟨15,13,27*Kp.a+20,147808829414345923316083210206383297601,U.a,by decide⟩
def secondPair : RedV48.AffPair := ⟨41,2,3*P2.a+2,49269609804781974438694403402127765867,27*P2.a+20,by decide⟩
def nPair : RedV48.AffPair := ⟨26,2,3*N.a+2,1824800363140073127359051977856583921,27*N.a+20,by decide⟩
def Guard (w : Nat) : Prop :=
  (∃ n : Nat, orbit (Y (Kp.at w)) n=orbit (U.at w) n) ∧
  (∃ n m : Nat, orbit (X (P2.at w)) n=orbit (Y (P2.at w)) m) ∧
  (∃ n m : Nat, orbit (X (N.at w)) n=orbit (Y (N.at w)) m)
theorem guardDense (k r : Nat) : ∃ n s : Nat, s<2^n ∧ ∀ t : Nat, Guard (r+2^k*(s+2^n*t)) := by
  obtain ⟨n,s,hs,H⟩:=RedV48.network [centerPair,secondPair,nPair] k r
  refine ⟨n,s,hs,?_⟩
  intro t
  let w:=r+2^k*(s+2^n*t)
  change Guard w
  have C:=H t centerPair (by simp)
  have P:=H t secondPair (by simp)
  have N0:=H t nPair (by simp)
  obtain ⟨a,E⟩:=C
  obtain ⟨b,F⟩:=P
  obtain ⟨c,G⟩:=N0
  refine ⟨⟨a,?_⟩,⟨b,b,?_⟩,⟨c,c,?_⟩⟩
  · have L:Y (Kp.at w)=27*Kp.a+20+2^15*147808829414345923316083210206383297601*w := by dsimp [Kp,Prog.at,Y] <;> omega
    have R:U.at w=U.a+3^13*(2^15*147808829414345923316083210206383297601)*w := by dsimp [U,Prog.at]
    rw [L,R];exact E
  · have L:X (P2.at w)=3*P2.a+2+2^41*49269609804781974438694403402127765867*w := by dsimp [P2,Prog.at,X] <;> omega
    have R:Y (P2.at w)=27*P2.a+20+3^2*(2^41*49269609804781974438694403402127765867)*w := by dsimp [P2,Prog.at,Y] <;> omega
    rw [L,R];exact F
  · have L:X (N.at w)=3*N.a+2+2^26*1824800363140073127359051977856583921*w := by dsimp [N,J,Prog.at,X] <;> omega
    have R:Y (N.at w)=27*N.a+20+3^2*(2^26*1824800363140073127359051977856583921)*w := by dsimp [N,J,Prog.at,Y] <;> omega
    rw [L,R];exact G
theorem paidP2 (w : Nat) (G : Guard w) : Transfer (P2.at w) := by
  obtain ⟨n,m,E⟩:=G.2.1
  intro c
  have d:Converges (orbit (X (P2.at w)) n):=(converges_shift _ _).mpr c
  rw [E] at d
  exact (converges_shift _ _).mp d
theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  have H1 := shift_meet (xp M) 8 (xp Kp) 1 (by decide +kernel) w
  have H2 := shift_meet U 0 (xp P2) 26 (by decide +kernel) w
  obtain ⟨n,E⟩:=G.1
  have Hc : Converges (Y (Kp.at w)) → Converges (U.at w) := by
    intro h
    have c:Converges (orbit (Y (Kp.at w)) n):=(converges_shift _ _).mpr h
    rw [E] at c
    exact (converges_shift _ _).mp c
  have H3 := shift_meet (yp P2) 27 (yp M) 8 (by decide +kernel) w
  rw [xp_at,xp_at] at H1
  rw [xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (paidP2 w G (H2 (Hc (paidJ w get (H1 H)))))
theorem transferN (w : Nat) (G : Guard w) : Transfer (N.at w) := by
  obtain ⟨n,m,E⟩:=G.2.2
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
#print axioms transferM
end RedV50UniformLift
