import Job59Run2Delta1021
namespace ExtraEvenBank1021
open Phase85Unweighted CentralBridge K16Q64 CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

structure Row where
  a : Nat
  d : Nat
  ja : Nat
  jd : Nat
deriving DecidableEq
def s (r : Row) (u : Nat) := r.a+r.d*u
def t (r : Row) (u : Nat) := Gap54Normalize1021.t (s r u)
def sub (p : Prog) (r : Row) : Prog := ⟨p.at r.a,p.d*r.d⟩
theorem subAt (p : Prog) (r : Row) (u : Nat) : (sub p r).at u=p.at (s r u) := by
  simp only [sub,Prog.at,s,Nat.mul_add,Nat.mul_assoc];omega

def J (r : Row) : Prog := ⟨r.ja,r.jd⟩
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
  meet (sub Gap54Normalize1021.L r) 36 (xp (J r)) 14=true ∧
  meet (yp (J r)) 0 (sub Gap54Normalize1021.R r) 22=true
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
  obtain ⟨ok,sep,a,b,gate,W,pa,pd,l,rr⟩:=H
  have Jpaid := Q19Exact.payExact (p:=J r) (w:=u) ok sep (price r u W pa pd) ⟨Q19Exact.notPhase u a,Q19Exact.notPhase u b⟩ gate get
  have L := shift_meet (sub Gap54Normalize1021.L r) 36 (xp (J r)) 14 l u
  have R := shift_meet (yp (J r)) 0 (sub Gap54Normalize1021.R r) 22 rr u
  rw [subAt,xp_at] at L
  rw [yp_at,subAt] at R
  apply Gap54Normalize1021.paid (s r u) _ get
  rw [←Gap54Normalize1021.diff54]
  exact fun H => R (Jpaid (L H))

def row1544 : Row := ⟨15554972039,68719476736,637108717344483159019880438436694917874762878310570,2814648433224424549233793050026646310650443213488128⟩
def row9501 : Row := ⟨67383986567,68719476736,2759948725239637831559063831941288940134743761432689,2814648433224424549233793050026646310650443213488128⟩
#eval (decide (OK row1544),decide (OK row9501))
#eval (decide (Q19Exact.checkLeaf (J row1544)),decide (Q19Exact.checkLeaf (J row9501)))
#print axioms paid
end ExtraEvenBank1021
