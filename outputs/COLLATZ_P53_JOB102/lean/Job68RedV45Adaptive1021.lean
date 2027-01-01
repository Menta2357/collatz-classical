import Job67RationalHeightDelta
import RedV45Origin
import RedV44UniversalCut13
namespace RedV45Adaptive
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
def Kp : Prog := ⟨644641265172814867689122253741914301148221,807233287041547869203569105340461315964928⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*65536⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*65536⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*65536⟩
def Kplus : Prog := ⟨Kp.a+2,Kp.d⟩
def A : Prog := ⟨1223811151851515725378568028588165431086078,1532481943367938532941150723419782029527168⟩
def L : Prog := ⟨3*A.a-2,3*A.d⟩
theorem LAt (w : Nat) : L.at w=3*A.at w-2 := by dsimp [L,A,Prog.at];omega
theorem cutRelation (w : Nat) : 243*(Kp.at w+2)+51=128*(A.at w+2) := by
  dsimp [Kp,A,Prog.at];omega
theorem KplusAt (w : Nat) : Kplus.at w=Kp.at w+2 := by dsimp [Kplus, Kp,Prog.at];omega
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

def Guard (w : Nat) : Prop := ∃ k u n : Nat, 0<u ∧ A.at w+2=2^(k+7)*u ∧
  (3^(k+6)*u)%4=1 ∧ orbit (27*2^(k+1)*u+1) n=orbit (243*2^(k+1)*u-1) n

theorem guardEveryHeight (k m : Nat) : ∃ w0 wd : Nat, 0<wd ∧ ∀ t : Nat, Guard (w0+wd*t) := by
  obtain ⟨w0,wd,n,hd,H⟩:=RedV45.originProgressions k m ((A.a+2)/128) (A.d/128) (by decide)
  refine ⟨w0,wd,hd,?_⟩
  intro t
  obtain ⟨u,hu,E,ph,M⟩:=H t
  refine ⟨k,u,n,hu,?_,ph,M⟩
  have P:A.at (w0+wd*t)+2=128*((A.a+2)/128+(A.d/128)*(w0+wd*t)) := by
    dsimp [A,Prog.at];omega
  rw [P,E,show 2^(k+7)=128*2^k by rw [show k+7=7+k by omega,Nat.pow_add],Nat.mul_assoc]

theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  obtain ⟨k,u,n,hu,E,ph,H⟩:=G
  have CR:=cutRelation w
  rw [E,show 2^(k+7)=64*2^(k+1) by rw [show k+7=6+(k+1) by omega,Nat.pow_add]] at CR
  have P : 243*(Kp.at w+2)+51=8192*(2^(k+1)*u) := by
    calc
      _=128*(64*2^(k+1)*u) := CR
      _=(128*64)*(2^(k+1)*u) := by ac_rfl
      _=8192*(2^(k+1)*u) := by rfl
  have C:=RedV44UniversalCut13.fromRelation (2^(k+1)*u) (Kp.at w) P
  have Meet : orbit (Kp.at w+2) (13+n)=orbit (X (Kp.at w)) (13+n) := by
    rw [orbit_add (Kp.at w+2) 13 n,orbit_add (X (Kp.at w)) 13 n]
    change orbit (orbit (Kp.at w+2) 13) n=orbit (orbit (3*Kp.at w+2) 13) n
    rw [C.1,C.2]
    simpa only [Nat.mul_assoc] using H
  have H1 := shift_meet (xp M) 8 Kplus 0 (by decide +kernel) w
  have H2 := shift_meet (yp Kp) 0 (yp M) 8 (by decide +kernel) w
  rw [xp_at,KplusAt] at H1
  rw [yp_at,yp_at] at H2
  intro c
  have d := (converges_shift _ (13+n)).mpr (H1 c)
  rw [Meet] at d
  exact H2 (paidJ w get ((converges_shift _ _).mp d))

theorem transferN (w : Nat) (G : Guard w) : Transfer (N.at w) := by
  obtain ⟨k,u,n,hu,E,ph,H⟩:=G
  have EA:A.at w=RedV43Height.A (k+3) u := by unfold RedV43Height.A;rw [show k+3+4=k+7 by omega];omega
  have L1 := shift_meet (xp N) 19 L 0 (by decide +kernel) w
  have L2 := shift_meet A 0 (yp N) 19 (by decide +kernel) w
  rw [xp_at,LAt,EA] at L1
  rw [yp_at,EA] at L2
  have HN:=RedV43Height.meet (k+3) u hu (by simpa only [show k+3+3=k+6 by omega] using ph)
  intro c
  have d:Converges (3*RedV43Height.A (k+3) u-2):=L1 c
  have q:Converges (orbit (3*RedV43Height.A (k+3) u-2) (k+3+6)) := (converges_shift _ _).mpr d
  rw [←HN] at q
  exact L2 ((converges_shift _ _).mp q)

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
end RedV45Adaptive
