import TailH200JointThreeFrontier
namespace TailH200JointOneResidue2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
def root2 : Prog := ⟨86254,110592⟩
def q : Prog := ⟨1226725,1572864⟩
def i2 : Prog := ⟨194071,248832⟩
def p92 : Prog := ⟨33121570,42467328⟩
theorem paidQ (w outer : Nat) (s : Slack 15 outer (root2.at w)) (get : Get outer) :
    Transfer (q.at w) := by
  have H := AutoRank.upper weights522 q.a q.d w
  rw [show AutoRank.high weights522 q.a q.d=1 by decide +kernel] at H
  have wi : newRank (q.at w)≤2*q.at w+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*q.at w+1) H
  have wr : 2*root2.at w+1≤newRank (root2.at w) := by
    have H := Nat.mul_le_mul_right (2*root2.at w+1)
      (AutoRank.baseBound (fun g => decide (root2.at w%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have size : 2*q.at w+1≤15*(2*root2.at w+1) := by dsimp [q,root2,Prog.at];omega
  have price := Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 15 wr))
  exact Q19Exact.payExact (by decide +kernel) (by decide +kernel)
    (TailBudget.payDetour 15 outer (root2.at w) (q.at w) s price)
    ⟨Q19Exact.notPhase w (by decide +kernel), Q19Exact.notPhase w (by decide +kernel)⟩
    (by decide +kernel) get
theorem jointOne (w outer : Nat) (s : Slack 15 outer (root2.at w)) (get : Get outer)
    (last : Transfer (p92.at w)) : Transfer (root2.at w) := by
  intro hx
  have xq := shift_meet (xp root2) 6 (xp q) 13 (by decide +kernel) w (by rw [xp_at];exact hx)
  rw [xp_at] at xq
  have yq := paidQ w outer s get xq
  have xi := shift_meet (yp q) 11 (xp i2) 2 (by decide +kernel) w (by rw [yp_at];exact yq)
  rw [xp_at] at xi
  have s' : Slack 3 outer (root.at (2+3*w)) := by
    rw [show root.at (2+3*w)=root2.at w by dsimp [root,root2,Prog.at];omega]
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank (root2.at w)) (by decide : 4096*3≤4096*15)) s
  have ti := TailH200JointFive.paidI (2+3*w) outer s' get
  rw [show TailH200JointFive.i.at (2+3*w)=i2.at w by dsimp [TailH200JointFive.i,TailH200P8Admission.p,i2,Prog.at];omega] at ti
  have yi := ti xi
  have x9 := shift_meet (yp i2) 0 (xp p92) 9 (by decide +kernel) w (by rw [yp_at];exact yi)
  rw [xp_at] at x9
  have y9 := last x9
  have h := shift_meet (yp p92) 17 (yp root2) 10 (by decide +kernel) w (by rw [yp_at];exact y9)
  rwa [yp_at] at h
theorem residueTwo (w outer : Nat) (s : Slack 15 outer (root.at (2+3*w))) (get : Get outer)
    (last : Transfer (p9.at (2+3*w))) : Transfer (root.at (2+3*w)) := by
  rw [show root.at (2+3*w)=root2.at w by dsimp [root,root2,Prog.at];omega] at s ⊢
  rw [show p9.at (2+3*w)=p92.at w by dsimp [p9,p92,Prog.at];omega] at last
  exact jointOne w outer s get last
end TailH200JointOneResidue2
