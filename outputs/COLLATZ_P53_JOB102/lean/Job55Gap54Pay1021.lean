import Job55Gap54Normalize1021
namespace Gap54Pay1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def t (u : Nat) := Gap54Normalize1021.t (6+512*u)
def J : Prog := ⟨19485754404603221872430927902233363336571,1532481943367938532941150723419782029527168⟩
def M : Prog := ⟨526115368924286990555635053360300810087437,41377012470934340389411069532334114797233536⟩
def N : Prog := ⟨3*M.a+41,3*M.d⟩
def P : Prog := ⟨M.a+3,M.d⟩
def L : Prog := ⟨Gap54Normalize1021.L.at 6,Gap54Normalize1021.L.d*512⟩
def R : Prog := ⟨Gap54Normalize1021.R.at 6,Gap54Normalize1021.R.d*512⟩

theorem ok : Q19Exact.checkLeaf J := by decide +kernel
theorem sep : Q19Exact.separate J := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate J.a J.d := by decide +kernel
theorem weight : AutoRank.high weights522 J.a J.d=1 := by decide +kernel
theorem price (u : Nat) : NewDown (Q19Second.org (t u)) (J.at u) := by
  let org := Q19Second.org (t u)
  have lo := Nat.mul_le_mul_right (2*org+1) (show 1≤AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 J.a J.d u
  rw [weight] at hi
  unfold NewDown newRank AutoRank.rank
  change 4096*(AutoRank.wt weights522 (J.at u)*(2*J.at u+1))<729*(AutoRank.wt weights522 org*(2*org+1))
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*J.at u+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul]
  dsimp [org,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,t,Gap54Normalize1021.t,J,Prog.at]
  omega

theorem paidJ (u : Nat) (get : Get (Q19Second.org (t u))) : Transfer (J.at u) :=
  Q19Exact.payExact ok sep (price u)
    ⟨Q19Exact.notPhase u (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase u (by decide +kernel : Q19Exact.neq J 1021)⟩ gate get

theorem near (u : Nat) (get : Get (Q19Second.org (t u))) :
    Converges (Gap54Normalize1021.R.at (6+512*u)+54) → Converges (Gap54Normalize1021.R.at (6+512*u)) := by
  rw [←Gap54Normalize1021.diff54]
  have A := shift_meet L 2 N 0 (by decide +kernel) u
  have B := shift_meet N 7 P 7 (by decide +kernel) u
  have C := shift_meet P 2 (xp J) 2 (by decide +kernel) u
  have D := shift_meet (yp J) 0 M 0 (by decide +kernel) u
  have E := shift_meet M 0 R 2 (by decide +kernel) u
  rw [xp_at] at C
  rw [yp_at] at D
  have EL : L.at u=Gap54Normalize1021.L.at (6+512*u) := by dsimp [L,Gap54Normalize1021.L,Gap54Normalize1021.W,Prog.at];omega
  have ER : R.at u=Gap54Normalize1021.R.at (6+512*u) := by dsimp [R,Gap54Normalize1021.R,Gap54Normalize1021.W,Prog.at];omega
  rw [EL] at A
  rw [ER] at E
  exact fun H => E (D (paidJ u get (C (B (A H)))))

theorem paid1021 (u : Nat) (get : Get (Q19Second.org (t u))) : Transfer (Q19Second.org (t u)) :=
  Gap54Normalize1021.paid (6+512*u) (near u get) get
end Gap54Pay1021
