import Anchor7H94
namespace NexoAnchor7Height
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted P53Balance
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def U : Prog := ⟨16708684895897239148841,22132354542354302386176⟩
def t (w : Nat) := 32768*U.at w
def s (w : Nat) := 17+150994944*U.at w
def J (w : Nat) := 7+67108864*U.at w
def Safe (p : Prog) : Prop :=
  Q19Exact.checkLeaf p ∧ Q19Exact.separate p ∧ AvoidGate p.a p.d ∧
  Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021 ∧ AutoRank.high weights522 p.a p.d = 1
instance (p : Prog) : Decidable (Safe p) := by unfold Safe; infer_instance
theorem pay {i : Nat} (p : Prog) (ok : Safe p) (w : Nat) (down : NewDown i (p.at w))
    (get : Rest28Triple.Get i) : Transfer (p.at w) :=
  Q19Exact.payExact ok.1 ok.2.1 down ⟨Q19Exact.notPhase w ok.2.2.2.1,Q19Exact.notPhase w ok.2.2.2.2.1⟩ ok.2.2.1 get
theorem weightBound (p : Prog) (ok : Safe p) (w : Nat) : newRank (p.at w) ≤ 2*p.at w+1 := by
  have H := AutoRank.upper weights522 p.a p.d w
  rw [ok.2.2.2.2.2] at H
  change AutoRank.wt weights522 (p.a+p.d*w)*(2*(p.a+p.d*w)+1) ≤ 2*(p.a+p.d*w)+1
  simpa using Nat.mul_le_mul_right (2*(p.a+p.d*w)+1) H
theorem originRank (i : Nat) : 2*i+1 ≤ newRank i := by
  unfold newRank AutoRank.rank AutoRank.wt
  have H := AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522
  simpa using Nat.mul_le_mul_right (2*i+1) H
theorem anchorEq (w : Nat) : J w = 7+2048*t w := by simp [J,t]; omega
theorem branchEq (w : Nat) : 109221+28311552*t w = 4773+6144*s w := by simp [t,s]; omega
def K1 : Prog := ⟨161467324170857565122166685434993,213879912621499745085421535625216⟩
theorem eqK1 (w : Nat) : K1.at w = 1137+294912*t w := by dsimp [K1,t,s,U,Prog.at]; omega
theorem safeK1 : Safe K1 := by decide +kernel
def L1 : Prog := ⟨31001726240804652503456003603518795,41064943223327951056400934840041472⟩
theorem eqL1 (w : Nat) : L1.at w = 9547+12288*s w := by dsimp [L1,t,s,U,Prog.at]; omega
theorem safeL1 : Safe L1 := by decide +kernel
def L2 : Prog := ⟨248013809926437220027648028828150365,328519545786623608451207478720331776⟩
theorem eqL2 (w : Nat) : L2.at w = 76381+98304*s w := by dsimp [L2,t,s,U,Prog.at]; omega
theorem safeL2 : Safe L2 := by decide +kernel
def L3 : Prog := ⟨744041429779311660082944086484451093,985558637359870825353622436160995328⟩
theorem eqL3 (w : Nat) : L3.at w = 229141+294912*s w := by dsimp [L3,t,s,U,Prog.at]; omega
theorem safeL3 : Safe L3 := by decide +kernel
def K3 : Prog := ⟨6539426628919731387447750760117243,8662136461170739675959572192821248⟩
theorem eqK3 (w : Nat) : K3.at w = 46075+11943936*t w := by dsimp [K3,t,s,U,Prog.at]; omega
theorem safeK3 : Safe K3 := by decide +kernel
def K4 : Prog := ⟨45412684923053690190609380278591,60153725424796803305274806894592⟩
theorem eqK4 (w : Nat) : K4.at w = 319+82944*t w := by dsimp [K4,t,s,U,Prog.at]; omega
theorem safeK4 : Safe K4 := by decide +kernel
def K5 : Prog := ⟨20667817493869768335637335735678949,27376628815551967370933956560027648⟩
theorem eqK5 (w : Nat) : K5.at w = 145381+37748736*t w := by dsimp [K5,t,s,U,Prog.at]; omega
theorem safeK5 : Safe K5 := by decide +kernel
def K6 : Prog := ⟨322934648341715130244333370869981,427759825242999490170843071250432⟩
theorem eqK6 (w : Nat) : K6.at w = 2269+589824*t w := by dsimp [K6,t,s,U,Prog.at]; omega
theorem safeK6 : Safe K6 := by decide +kernel
theorem anchorPay (i w : Nat) (get : Rest28Triple.Get i)
    (dK1 : NewDown i (K1.at w))
    (dL1 : NewDown i (L1.at w))
    (dL2 : NewDown i (L2.at w))
    (dL3 : NewDown i (L3.at w))
    (dK3 : NewDown i (K3.at w))
    (dK4 : NewDown i (K4.at w))
    (dK5 : NewDown i (K5.at w))
    (dK6 : NewDown i (K6.at w))
    : Transfer (J w) := by
  have PK1 := pay K1 safeK1 w dK1 get
  rw [eqK1] at PK1
  have PL1 := pay L1 safeL1 w dL1 get
  rw [eqL1] at PL1
  have PL2 := pay L2 safeL2 w dL2 get
  rw [eqL2] at PL2
  have PL3 := pay L3 safeL3 w dL3 get
  rw [eqL3] at PL3
  have PK3 := pay K3 safeK3 w dK3 get
  rw [eqK3] at PK3
  have PK4 := pay K4 safeK4 w dK4 get
  rw [eqK4] at PK4
  have PK5 := pay K5 safeK5 w dK5 get
  rw [eqK5] at PK5
  have PK6 := pay K6 safeK6 w dK6 get
  rw [eqK6] at PK6
  have P2 : Transfer (109221+28311552*t w) := by
    rw [branchEq]
    intro hx
    have x0 := (P53Three.meeting (P53Repair677.path2_0 (s w)) (P53Repair677.path2_1 (s w))).mp hx
    have y0 := PL1 x0
    have x1 := (P53Three.meeting (P53Repair677.path2_2 (s w)) (P53Repair677.path2_3 (s w))).mp y0
    have y1 := PL2 x1
    have x2 := (P53Three.meeting (P53Repair677.path2_4 (s w)) (P53Repair677.path2_5 (s w))).mp y1
    have y2 := PL3 x2
    exact (P53Three.meeting (P53Repair677.path2_6 (s w)) (P53Repair677.path2_7 (s w))).mp y2
  rw [anchorEq]
  intro hx
  have x0 := (P53Three.meeting (PhaseSeven.p00 (t w)) (PhaseSeven.p01 (t w))).mp hx
  have x1 := (P53Three.meeting (PhaseSeven.p02 (t w)) (PhaseSeven.p03 (t w))).mp (PK1 x0)
  have x2 := (P53Three.meeting (PhaseSeven.p04 (t w)) (PhaseSeven.p05 (t w))).mp (P2 x1)
  have x3 := (P53Three.meeting (PhaseSeven.p06 (t w)) (PhaseSeven.p07 (t w))).mp (PK3 x2)
  have x4 := (P53Three.meeting (PhaseSeven.p08 (t w)) (PhaseSeven.p09 (t w))).mp (PK4 x3)
  have x5 := (P53Three.meeting (PhaseSeven.p10 (t w)) (PhaseSeven.p11 (t w))).mp (PK5 x4)
  exact (P53Three.meeting (PhaseSeven.p12 (t w)) (PhaseSeven.p13 (t w))).mp (PK6 x5)
end NexoAnchor7Height
#print axioms NexoAnchor7Height.anchorPay
