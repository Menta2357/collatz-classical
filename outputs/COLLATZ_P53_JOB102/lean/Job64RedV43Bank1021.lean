import Job63ThreeEvenOddDelta1021
namespace RedV43Bank1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open RedV41Bank1021 (t J M N Z V O orgAt price zAt vAt transferM transferJ)
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
structure Row where
  a : Nat
  l : Nat
  r : Nat
  n : Nat
deriving DecidableEq
def OK (row : Row) : Prop :=
  let a := row.a
  Q19Exact.checkLeaf (RedV41Bank1021.K a) ∧ Q19Exact.separate (RedV41Bank1021.K a) ∧ Q19Exact.neq (RedV41Bank1021.K a) 167 ∧ Q19Exact.neq (RedV41Bank1021.K a) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate (RedV41Bank1021.K a).a (RedV41Bank1021.K a).d ∧ AutoRank.high weights522 (RedV41Bank1021.K a).a (RedV41Bank1021.K a).d=1 ∧
  4096*(2*(RedV41Bank1021.K a).a+1)<729*(2*(O a).a+1) ∧ 4096*(RedV41Bank1021.K a).d≤729*(O a).d ∧
  meet (Z a) 1 (xp (J a)) 6=true ∧
  meet (xp (J a)) 1 (xp (M a)) 2=true ∧
  meet (xp (M a)) row.l (xp (RedV41Bank1021.K a)) row.r=true ∧
  meet (yp (RedV41Bank1021.K a)) 0 (yp (M a)) 8=true ∧
  meet (yp (M a)) 0 (xp (N a)) 4=true ∧
  meet (xp (N a)) row.n (yp (N a)) row.n=true ∧
  meet (yp (N a)) 10 (yp (J a)) 5=true ∧
  meet (yp (J a)) 5 (V a) 0=true
instance (row : Row) : Decidable (OK row) := by unfold OK; infer_instance

def rows : List Row := [⟨150,25,17,25⟩, ⟨534,27,19,25⟩, ⟨598,28,20,25⟩, ⟨1174,25,17,25⟩, ⟨1430,26,18,25⟩, ⟨2198,25,17,25⟩, ⟨2966,27,19,25⟩, ⟨3222,25,17,25⟩, ⟨3478,26,18,25⟩, ⟨3606,28,20,25⟩, ⟨3990,28,20,25⟩, ⟨4246,25,17,25⟩, ⟨4630,27,19,25⟩, ⟨5270,25,17,25⟩, ⟨5526,26,18,25⟩, ⟨6294,25,17,25⟩, ⟨7062,27,19,25⟩, ⟨7318,25,17,25⟩, ⟨7574,26,18,25⟩, ⟨1158,26,18,26⟩, ⟨2694,27,19,26⟩, ⟨3206,26,18,26⟩, ⟨3718,28,20,26⟩, ⟨5254,26,18,26⟩, ⟨6790,27,19,26⟩, ⟨7302,26,18,26⟩, ⟨7558,28,20,26⟩]
theorem allOK : rows.all (fun r => decide (OK r))=true := by decide +kernel
theorem rowOK (row : Row) (mem : row∈rows) : OK row :=
  of_decide_eq_true (List.all_eq_true.mp allOK row mem)
theorem generalN (a u n : Nat) (l : meet (xp (N a)) n (yp (N a)) n=true) : Transfer ((N a).at u) := by
  have H := shift_meet (xp (N a)) n (yp (N a)) n l u
  rw [xp_at,yp_at] at H
  exact H
theorem generalM (a u l r : Nat) (kpaid : Transfer ((RedV41Bank1021.K a).at u))
    (h : meet (xp (M a)) l (xp (RedV41Bank1021.K a)) r=true)
    (g : meet (yp (RedV41Bank1021.K a)) 0 (yp (M a)) 8=true) : Transfer ((M a).at u) := by
  have H1 := shift_meet (xp (M a)) l (xp (RedV41Bank1021.K a)) r h u
  have H2 := shift_meet (yp (RedV41Bank1021.K a)) 0 (yp (M a)) 8 g u
  rw [xp_at,xp_at] at H1
  rw [yp_at,yp_at] at H2
  exact fun H => H2 (kpaid (H1 H))
theorem bridge (row : Row) (u : Nat) (H : OK row) (get : Get (Q19Second.org (t row.a u))) :
    Converges (Q19Second.z.at (t row.a u)) → Converges (Q19Second.highZ.at (t row.a u)) := by
  let a := row.a
  change Get (Q19Second.org (t a u)) at get
  change Converges (Q19Second.z.at (t a u)) → Converges (Q19Second.highZ.at (t a u))
  dsimp only [OK] at H
  obtain ⟨ok,sep,oa,ob,gate,W,pa,pd,l1,l2,l3,l4,l5,l6,l7,l8⟩:=H
  have Kpaid := Q19Exact.payExact (p:=RedV41Bank1021.K a) (w:=u) ok sep (price a u W pa pd) ⟨Q19Exact.notPhase u oa,Q19Exact.notPhase u ob⟩ gate get
  have Jpaid := transferJ a u (generalM a u row.l row.r Kpaid l3 l4) (generalN a u row.n l6) l2 l5 l7
  have H1 := shift_meet (Z a) 1 (xp (J a)) 6 l1 u
  have H2 := shift_meet (yp (J a)) 5 (V a) 0 l8 u
  rw [zAt,xp_at] at H1
  rw [yp_at,vAt] at H2
  exact fun hx => H2 (Jpaid (H1 hx))
theorem paid (row : Row) (u : Nat) (H : OK row) (get : Get (Q19Second.org (t row.a u))) : Transfer (Q19Second.org (t row.a u)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t row.a u)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t row.a u)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge row u H get (L h)))
#print axioms paid
#print axioms allOK
end RedV43Bank1021
