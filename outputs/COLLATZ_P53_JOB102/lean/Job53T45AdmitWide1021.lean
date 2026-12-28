import Job51AllDelta
namespace T45AdmitWide1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def t (u : Nat) := 45+512*u
def J : Prog := ⟨49539950599945730746966498115694428695,553657947216425150345383474170412425216⟩
def Z : Prog := ⟨Q19Second.z.at 45, Q19Second.z.d*512⟩
def V : Prog := ⟨27*Z.a-1,27*Z.d⟩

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
  dsimp [org,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,t,J,Prog.at]
  omega

theorem paidJ (u : Nat) (get : Get (Q19Second.org (t u))) : Transfer (J.at u) :=
  Q19Exact.payExact ok sep (price u)
    ⟨Q19Exact.notPhase u (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase u (by decide +kernel : Q19Exact.neq J 1021)⟩ gate get

theorem bridge (u : Nat) (get : Get (Q19Second.org (t u))) :
    Converges (Q19Second.z.at (t u)) → Converges (Q19Second.highZ.at (t u)) := by
  have L := shift_meet Z 0 (xp J) 4 (by decide +kernel) u
  have R := shift_meet (yp J) 13 V 9 (by decide +kernel) u
  rw [xp_at] at L
  rw [yp_at] at R
  have EZ : Z.at u=Q19Second.z.at (t u) := by dsimp [Z,Q19Second.z,t,Prog.at];omega
  have EV : V.at u=Q19Second.highZ.at (t u) := by dsimp [V,Z,Q19Second.highZ,Q19Second.z,t,Prog.at];omega
  rw [EZ] at L
  rw [EV] at R
  exact fun H => R (paidJ u get (L H))
theorem paid1021 (u : Nat) (get : Get (Q19Second.org (t u))) : Transfer (Q19Second.org (t u)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t u)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t u)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge u get (L h)))
end T45AdmitWide1021
