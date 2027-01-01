import Job58Gap8Delta1021
namespace Run2Bank1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

structure Row where
  a : Nat
  d : Nat
  k : Nat
deriving DecidableEq
def s (r : Row) (u : Nat) := r.a+r.d*u
def t (r : Row) (u : Nat) := Gap54Normalize1021.t (s r u)
def sub (p : Prog) (r : Row) : Prog := ⟨p.at r.a,p.d*r.d⟩
theorem subAt (p : Prog) (r : Row) (u : Nat) : (sub p r).at u=p.at (s r u) := by
  simp only [sub,Prog.at,s,Nat.mul_add,Nat.mul_assoc];omega

def J (r : Row) : Prog := ⟨(27*Gap54Normalize1021.W.at r.a-66)/16,27*Gap54Normalize1021.W.d*r.d/16⟩
def B (r : Row) : Prog := ⟨16*(J r).a+65,16*(J r).d⟩
def O (r : Row) : Prog := ⟨Q19Second.org (t r 0),Q19Second.D*2048*r.d⟩
theorem orgAt (r : Row) (u : Nat) : (O r).at u=Q19Second.org (t r u) := by
  have E (q : Nat) : Q19Second.org q=Q19Second.A+Q19Second.D*q := by
    unfold Q19Second.org Q19Mask.org Q19Mask.w Q19Second.u Q19Second.A Q19Second.D Q19Mask.A Q19Mask.D Rest28Shadow34.a Rest28Shadow34.ad
    omega
  simp only [O,Prog.at,E,t,s,Gap54Normalize1021.t,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
  omega

def OK (r : Row) : Prop :=
  Q19Exact.checkLeaf (J r) ∧ Q19Exact.separate (J r) ∧
  Q19Exact.neq (J r) 167 ∧ Q19Exact.neq (J r) 1021 ∧
  JointGate92V7Last22Guard.AvoidGate (J r).a (J r).d ∧
  AutoRank.high weights522 (J r).a (J r).d=1 ∧
  4096*(2*(J r).a+1)<729*(2*(O r).a+1) ∧
  4096*(J r).d≤729*(O r).d ∧
  meet (sub Gap54Normalize1021.L r) 0 (B r) 0=true ∧
  meet (B r) (r.k+4) (xp (J r)) r.k=true ∧
  meet (yp (J r)) 0 (sub Gap54Normalize1021.R r) 4=true
instance (r : Row) : Decidable (OK r) := by unfold OK; infer_instance

theorem price (r : Row) (u : Nat) (W : AutoRank.high weights522 (J r).a (J r).d=1)
    (pa : 4096*(2*(J r).a+1)<729*(2*(O r).a+1)) (pd : 4096*(J r).d≤729*(O r).d) :
    NewDown (Q19Second.org (t r u)) ((J r).at u) := by
  rw [←orgAt]
  have lo := Nat.mul_le_mul_right (2*(O r).at u+1) (show 1≤AutoRank.wt weights522 ((O r).at u) from AutoRank.baseBound _ _)
  have hi := AutoRank.upper weights522 (J r).a (J r).d u
  rw [W] at hi
  unfold NewDown newRank AutoRank.rank
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right (2*(J r).at u+1) hi)) (Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left 729 lo))
  simp only [Nat.one_mul,Prog.at]
  have H := Nat.mul_le_mul_right u pd
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  omega

theorem paid (r : Row) (u : Nat) (H : OK r) (get : Get (Q19Second.org (t r u))) :
    Transfer (Q19Second.org (t r u)) := by
  obtain ⟨ok,sep,a,b,gate,W,pa,pd,l,c,rr⟩:=H
  have Jpaid := Q19Exact.payExact (p:=J r) (w:=u) ok sep (price r u W pa pd) ⟨Q19Exact.notPhase u a,Q19Exact.notPhase u b⟩ gate get
  have L := shift_meet (sub Gap54Normalize1021.L r) 0 (B r) 0 l u
  have C := shift_meet (B r) (r.k+4) (xp (J r)) r.k c u
  have R := shift_meet (yp (J r)) 0 (sub Gap54Normalize1021.R r) 4 rr u
  rw [subAt] at L
  rw [xp_at] at C
  rw [yp_at,subAt] at R
  apply Gap54Normalize1021.paid (s r u) _ get
  rw [←Gap54Normalize1021.diff54]
  exact fun H => R (Jpaid (C (L H)))

def row217 : Row := ⟨1243,8192,9⟩
def row257 : Row := ⟨7259,16384,10⟩
def row345 : Row := ⟨15579,16384,10⟩
#eval (decide (OK row217),decide (OK row257),decide (OK row345))
#eval (decide (Q19Exact.checkLeaf (J row217)),decide (Q19Exact.checkLeaf (J row257)),decide (Q19Exact.checkLeaf (J row345)))
#print axioms paid
end Run2Bank1021
