import Job65H9RationalDelta
import RedV44Recursive
namespace RedV44Adaptive
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) :=294+512*w
def t (w : Nat) :=111+512*s w
def J : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*294,1107315894432850300690766948340824850432*512⟩
def M : Prog := ⟨6*J.a+4,6*J.d⟩
def N : Prog := ⟨288*J.a+226,288*J.d⟩
def Kp : Prog := ⟨1855491195735136671494475911752606275095613,3228933148166191476814276421361845263859712⟩
def Z : Prog := ⟨Q19Second.z.at (t 0),Q19Second.z.d*262144⟩
def V : Prog := ⟨Q19Second.highZ.at (t 0),Q19Second.highZ.d*262144⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*262144⟩
def Kplus : Prog := ⟨Kp.a+2,Kp.d⟩
def tau (w : Nat) := 28312548763048350089942564571420383836+49269609804781974438694403402127765867*w
theorem KAt (w : Nat) : Kp.at w=RedV44Recursive.K (tau w) := by
  dsimp [Kp,Prog.at,RedV44Recursive.K,tau];omega
theorem KplusAt (w : Nat) : Kplus.at w=RedV44Recursive.K (tau w)+2 := by
  rw [←KAt]
  dsimp [Kplus,Prog.at];omega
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

def Guard (w : Nat) : Prop := ∃ k v : Nat, 0<v ∧ RedV44Recursive.B (tau w)=RedV43Height.A k v ∧ (3^(k+3)*v)%4=1
theorem transferM (w : Nat) (G : Guard w) (get : Get (Q19Second.org (t w))) : Transfer (M.at w) := by
  obtain ⟨k,v,hv,E,ph⟩:=G
  have H := RedV44Recursive.meet (tau w) k v hv E ph
  have H1 := shift_meet (xp M) 8 Kplus 0 (by decide +kernel) w
  have H2 := shift_meet (yp Kp) 0 (yp M) 8 (by decide +kernel) w
  have H3 : Converges (RedV44Recursive.K (tau w)+2) → Converges (3*RedV44Recursive.K (tau w)+2) := by
    intro c
    have d := (converges_shift _ (16+(k+6))).mpr c
    rw [H] at d
    exact (converges_shift _ (16+(k+6))).mp d
  rw [xp_at,KplusAt] at H1
  rw [yp_at,yp_at] at H2
  intro c
  have Kconv : Converges (X (Kp.at w)) := by
    rw [KAt]
    exact H3 (H1 c)
  exact H2 (paidJ w get Kconv)
theorem transferN (w : Nat) : Transfer (N.at w) := by
  have H := shift_meet (xp N) 27 (yp N) 27 (by decide +kernel) w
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
end RedV44Adaptive
