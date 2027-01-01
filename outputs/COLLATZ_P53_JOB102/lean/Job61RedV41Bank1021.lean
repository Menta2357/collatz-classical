import Job60ExtraEvenDelta1021
namespace RedV41Bank1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def t (a u : Nat) := 111+512*(a+8192*u)
def J (a : Nat) : Prog := ⟨241819840716626070567352173165948310767+1107315894432850300690766948340824850432*a,1107315894432850300690766948340824850432*8192⟩
def M (a : Nat) : Prog := ⟨6*(J a).a+4,6*(J a).d⟩
def N (a : Nat) : Prog := ⟨288*(J a).a+226,288*(J a).d⟩
def K (a : Nat) : Prog := ⟨1377239561581409417528122923734189988669+6306510055012092728152883635472354030976*a,6306510055012092728152883635472354030976*8192⟩
def Z (a : Nat) : Prog := ⟨Q19Second.z.at (t a 0),Q19Second.z.d*4194304⟩
def V (a : Nat) : Prog := ⟨Q19Second.highZ.at (t a 0),Q19Second.highZ.d*4194304⟩
def O (a : Nat) : Prog := ⟨Q19Second.org (t a 0),Q19Second.D*4194304⟩
theorem orgAt (a u : Nat) : (O a).at u=Q19Second.org (t a u) := by
  have E (q : Nat) : Q19Second.org q=Q19Second.A+Q19Second.D*q := by
    unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Q19Second.A Q19Second.D Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega
  simp only [O,Prog.at,E,t,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
  rw [show 512*(8192*u)=4194304*u by omega]
  omega
def OK (a : Nat) : Prop :=
  Q19Exact.checkLeaf (K a) ∧ Q19Exact.separate (K a) ∧ Q19Exact.neq (K a) 167 ∧ Q19Exact.neq (K a) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate (K a).a (K a).d ∧ AutoRank.high weights522 (K a).a (K a).d=1 ∧
  4096*(2*(K a).a+1)<729*(2*(O a).a+1) ∧ 4096*(K a).d≤729*(O a).d ∧
  meet (Z a) 1 (xp (J a)) 6=true ∧
  meet (xp (J a)) 1 (xp (M a)) 2=true ∧
  meet (xp (M a)) 28 (xp (K a)) 20=true ∧
  meet (yp (K a)) 0 (yp (M a)) 8=true ∧
  meet (yp (M a)) 0 (xp (N a)) 4=true ∧
  meet (xp (N a)) 24 (yp (N a)) 24=true ∧
  meet (yp (N a)) 10 (yp (J a)) 5=true ∧
  meet (yp (J a)) 5 (V a) 0=true
instance (a : Nat) : Decidable (OK a) := by unfold OK; infer_instance
theorem price (a u : Nat) (W : AutoRank.high weights522 (K a).a (K a).d=1)
    (pa : 4096*(2*(K a).a+1)<729*(2*(O a).a+1)) (pd : 4096*(K a).d≤729*(O a).d) :
    NewDown (Q19Second.org (t a u)) ((K a).at u) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*(O a).at u+1) (show 1≤AutoRank.wt weights522 ((O a).at u) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 (K a).a (K a).d u
  rw [W] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*(K a).at u+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul,Prog.at]
  have H := Nat.mul_le_mul_right u pd
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  omega
theorem zAt (a u : Nat) : (Z a).at u=Q19Second.z.at (t a u) := by
  dsimp [Z,Q19Second.z,t,Prog.at];omega
theorem sliceAt (p : Prog) (a u : Nat) : (Prog.mk (p.at (t a 0)) (p.d*4194304)).at u=p.at (t a u) := by
  simp only [Prog.at,t,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
  rw [show 512*(8192*u)=4194304*u by omega]
  omega
theorem vAt (a u : Nat) : (V a).at u=Q19Second.highZ.at (t a u) := sliceAt Q19Second.highZ a u
theorem transferM (a u : Nat) (kpaid : Transfer ((K a).at u))
    (l : meet (xp (M a)) 28 (xp (K a)) 20=true)
    (r : meet (yp (K a)) 0 (yp (M a)) 8=true) : Transfer ((M a).at u) := by
  have H1 := shift_meet (xp (M a)) 28 (xp (K a)) 20 l u
  have H2 := shift_meet (yp (K a)) 0 (yp (M a)) 8 r u
  rw [xp_at,xp_at] at H1
  rw [yp_at,yp_at] at H2
  exact fun H => H2 (kpaid (H1 H))
theorem transferN (a u : Nat) (l : meet (xp (N a)) 24 (yp (N a)) 24=true) : Transfer ((N a).at u) := by
  have H := shift_meet (xp (N a)) 24 (yp (N a)) 24 l u
  rw [xp_at,yp_at] at H
  exact H
theorem transferJ (a u : Nat) (mpaid : Transfer ((M a).at u)) (npaid : Transfer ((N a).at u))
    (l : meet (xp (J a)) 1 (xp (M a)) 2=true)
    (c : meet (yp (M a)) 0 (xp (N a)) 4=true)
    (r : meet (yp (N a)) 10 (yp (J a)) 5=true) : Transfer ((J a).at u) := by
  have H1 := shift_meet (xp (J a)) 1 (xp (M a)) 2 l u
  have H2 := shift_meet (yp (M a)) 0 (xp (N a)) 4 c u
  have H3 := shift_meet (yp (N a)) 10 (yp (J a)) 5 r u
  rw [xp_at,xp_at] at H1
  rw [yp_at,xp_at] at H2
  rw [yp_at,yp_at] at H3
  exact fun H => H3 (npaid (H2 (mpaid (H1 H))))
theorem bridge (a u : Nat) (H : OK a) (get : Get (Q19Second.org (t a u))) :
    Converges (Q19Second.z.at (t a u)) → Converges (Q19Second.highZ.at (t a u)) := by
  obtain ⟨ok,sep,oa,ob,gate,W,pa,pd,l1,l2,l3,l4,l5,l6,l7,l8⟩:=H
  have Kpaid := Q19Exact.payExact (p:=K a) (w:=u) ok sep (price a u W pa pd) ⟨Q19Exact.notPhase u oa,Q19Exact.notPhase u ob⟩ gate get
  have Jpaid := transferJ a u (transferM a u Kpaid l3 l4) (transferN a u l6) l2 l5 l7
  have H1 := shift_meet (Z a) 1 (xp (J a)) 6 l1 u
  have H2 := shift_meet (yp (J a)) 5 (V a) 0 l8 u
  rw [zAt,xp_at] at H1
  rw [yp_at,vAt] at H2
  exact fun hx => H2 (Jpaid (H1 hx))
theorem paid (a u : Nat) (H : OK a) (get : Get (Q19Second.org (t a u))) : Transfer (Q19Second.org (t a u)) := by
  have L := shift_meet Q19Second.x 2 Q19Second.z 0 (by decide +kernel) (t a u)
  have R := shift_meet Q19Second.highZ 0 Q19Second.target 2 (by decide +kernel) (t a u)
  exact Q19Last.transfer_of_bridge _ get (fun h => R (bridge a u H get (L h)))
#eval (decide (OK 7342),decide (OK 6638))
#eval (decide (Q19Exact.checkLeaf (K 7342)),decide (Q19Exact.checkLeaf (K 6638)))
#print axioms paid
end RedV41Bank1021
