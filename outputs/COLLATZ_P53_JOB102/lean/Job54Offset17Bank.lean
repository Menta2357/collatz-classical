import Job51AllDelta
namespace Offset17Bank1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def J : Prog := ⟨878607582877114017391778706185524135,1081363178157080371768327097989086768⟩
def B : Prog := ⟨3*Q19Second.z.a-2,3*Q19Second.z.d⟩
def V : Prog := Q19Second.highZ
structure Row where
  a : Nat
  d : Nat
  k : Nat
deriving DecidableEq
def t (r : Row) (u : Nat) := r.a+r.d*u
def sub (p : Prog) (r : Row) : Prog := ⟨p.at r.a,p.d*r.d⟩
theorem subAt (p : Prog) (r : Row) (u : Nat) : (sub p r).at u=p.at (t r u) := by
  simp only [sub,Prog.at,t,Nat.mul_add,Nat.mul_assoc];omega

-- One source and initial four steps, for every natural parameter.
theorem leftAll (t : Nat) : Converges (Q19Second.z.at t) → Converges (X (J.at t)) := by
  have E := shift_meet Q19Second.z 0 (xp J) 4 (by decide +kernel) t
  rwa [xp_at] at E
theorem rightAll (t : Nat) : Converges (Y (J.at t)) → Converges (B.at t) := by
  have E := shift_meet (yp J) 4 B 0 (by decide +kernel) t
  rwa [yp_at] at E

def OK (r : Row) : Prop :=
  Q19Exact.checkLeaf (sub J r) ∧ Q19Exact.separate (sub J r) ∧
  Q19Exact.neq (sub J r) 167 ∧ Q19Exact.neq (sub J r) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate (sub J r).a (sub J r).d ∧
  AutoRank.high weights522 (sub J r).a (sub J r).d=1 ∧
  meet (sub B r) r.k (sub V r) r.k=true
instance (r : Row) : Decidable (OK r) := by unfold OK; infer_instance

theorem price (r : Row) (u : Nat) (W : AutoRank.high weights522 (sub J r).a (sub J r).d=1) :
    NewDown (Q19Second.org (t r u)) ((sub J r).at u) := by
  let org := Q19Second.org (t r u)
  have lo := Nat.mul_le_mul_right (2*org+1) (show 1≤AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 (sub J r).a (sub J r).d u
  rw [W] at hi
  unfold NewDown newRank AutoRank.rank
  change 4096*(AutoRank.wt weights522 ((sub J r).at u)*(2*(sub J r).at u+1))<729*(AutoRank.wt weights522 org*(2*org+1))
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*(sub J r).at u+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul,subAt]
  dsimp only [org,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,Rest28Shadow34.ad,J,Prog.at]
  omega

theorem paid (r : Row) (u : Nat) (H : OK r) (get : Get (Q19Second.org (t r u))) :
    Transfer (Q19Second.org (t r u)) := by
  obtain ⟨ok,sep,a,b,gate,W,right⟩:=H
  have Jpaid := Q19Exact.payExact (p:=sub J r) (w:=u) ok sep (price r u W) ⟨Q19Exact.notPhase u a,Q19Exact.notPhase u b⟩ gate get
  rw [subAt] at Jpaid
  have R := shift_meet (sub B r) r.k (sub V r) r.k right u
  rw [subAt,subAt] at R
  change Converges (B.at (t r u)) → Converges (Q19Second.highZ.at (t r u)) at R
  have l := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t r u)
  have h := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t r u)
  exact Q19Last.transfer_of_bridge _ get (fun x => h (R (rightAll _ (Jpaid (leftAll _ (l x))))))

def row37 : Row := ⟨37,128,7⟩
def row133 : Row := ⟨133,512,9⟩
def row197 : Row := ⟨197,256,8⟩
#eval decide (OK row37)
#eval decide (OK row133)
#eval decide (OK row197)
#print axioms paid
#print axioms leftAll
#print axioms rightAll
end Offset17Bank1021
