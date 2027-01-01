import Job64RedV43Delta1021
namespace H9Rational1985
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def s (w : Nat) := 296039922536966023+2305843009213693952*w
def t (w : Nat) := Gap54Normalize1021.t (s w)
def Jp : Prog := ⟨179229959823780217609521171532846792420443880670719139782593,1396014923797008238526816228823732798658482601575013618286592⟩
def O : Prog := ⟨Q19Second.org (t 0),Q19Second.D*4722366482869645213696⟩
def Lp : Prog := ⟨Gap54Normalize1021.L.at (s 0),Gap54Normalize1021.L.d*2305843009213693952⟩
def Rp : Prog := ⟨Gap54Normalize1021.R.at (s 0),Gap54Normalize1021.R.d*2305843009213693952⟩
theorem orgAt (w : Nat) : O.at w=Q19Second.org (t w) := by
  dsimp [O,t,s,Gap54Normalize1021.t,Q19Second.org,Q19Mask.org,Q19Mask.w,Q19Second.u,Q19Second.D,Q19Mask.D,Rest28Shadow34.a,Rest28Shadow34.ad,Prog.at]
  omega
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
theorem LAt (w : Nat) : Lp.at w=Gap54Normalize1021.L.at (s w) := by
  dsimp [Lp,s,Gap54Normalize1021.L,Gap54Normalize1021.W,Prog.at];omega
theorem RAt (w : Nat) : Rp.at w=Gap54Normalize1021.R.at (s w) := by
  dsimp [Rp,s,Gap54Normalize1021.R,Gap54Normalize1021.W,Prog.at];omega
theorem meetL : meet Lp 9 (xp Jp) 21=true := by decide +kernel
theorem meetR : meet (yp Jp) 73 Rp 61=true := by decide +kernel
theorem bridge (w : Nat) (get:Get (Q19Second.org (t w))) :
    Converges (Gap54Normalize1021.L.at (s w)) → Converges (Gap54Normalize1021.R.at (s w)) := by
  have H1 := shift_meet Lp 9 (xp Jp) 21 meetL w
  have H2 := shift_meet (yp Jp) 73 Rp 61 meetR w
  rw [LAt,xp_at] at H1
  rw [yp_at,RAt] at H2
  exact fun H => H2 (paidJ w get (H1 H))
theorem paid (w : Nat) (get:Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  apply Gap54Normalize1021.paid (s w) _ get
  rw [←Gap54Normalize1021.diff54]
  exact bridge w get
#print axioms paid
#print axioms meetL
#print axioms meetR
end H9Rational1985
