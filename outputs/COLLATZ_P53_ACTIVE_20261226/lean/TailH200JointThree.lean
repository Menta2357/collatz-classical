import TailH200JointFive
namespace TailH200JointThree
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
def retained : List Prog := [p0,p3,p9]
def aux : Prog := ⟨169101,497664⟩
theorem paidAux (v outer : Nat) (s : Slack 14 outer (root.at v)) (get : Get outer) :
    Transfer (aux.at v) := by
  have H := AutoRank.upper weights522 aux.a aux.d v
  rw [show AutoRank.high weights522 aux.a aux.d=1 by decide +kernel] at H
  have wi : newRank (aux.at v)≤2*aux.at v+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*aux.at v+1) H
  have wr : 2*root.at v+1≤newRank (root.at v) := by
    have H := Nat.mul_le_mul_right (2*root.at v+1)
      (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have size : 2*aux.at v+1≤14*(2*root.at v+1) := by dsimp [aux,root,Prog.at];omega
  have price := Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 14 wr))
  exact Q19Exact.payExact (by decide +kernel) (by decide +kernel)
    (TailBudget.payDetour 14 outer (root.at v) (aux.at v) s price)
    ⟨Q19Exact.notPhase v (by decide +kernel), Q19Exact.notPhase v (by decide +kernel)⟩
    (by decide +kernel) get
theorem jointThree (v outer : Nat) (s : Slack 14 outer (root.at v)) (get : Get outer)
    (pay : ∀ p, p ∈ retained → Transfer (p.at v)) : Transfer (root.at v) := by
  intro hx
  have h0 : Converges (s0.at v) := by
    rw [show s0=xp root by decide +kernel,xp_at]
    exact hx
  have h1 := shift_meet s0 4 s1 0 (by decide +kernel) v h0
  have a0 := shift_meet s1 0 (xp p0) 7 (by decide +kernel) v h1
  rw [xp_at] at a0
  have b0 := pay p0 (by decide +kernel) a0
  have h2 := shift_meet (yp p0) 7 s2 0 (by decide +kernel) v (by rw [yp_at]; exact b0)
  have ai := shift_meet s2 3 (xp aux) 6 (by decide +kernel) v h2
  rw [xp_at] at ai
  have bi := paidAux v outer s get ai
  have h4 := shift_meet (yp aux) 6 s4 3 (by decide +kernel) v (by rw [yp_at]; exact bi)
  have a3 := shift_meet s4 0 (xp p3) 18 (by decide +kernel) v h4
  rw [xp_at] at a3
  have b3 := pay p3 (by decide +kernel) a3
  have h5 := shift_meet (yp p3) 18 s5 0 (by decide +kernel) v (by rw [yp_at]; exact b3)
  have xi := shift_meet s5 0 (xp TailH200JointFive.i) 2 (by decide +kernel) v h5
  rw [xp_at] at xi
  have sl : Slack 3 outer (root.at v) := by
    unfold Slack at *
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank (root.at v)) (by decide : 4096*3≤4096*14)) s
  have yi := TailH200JointFive.paidI v outer sl get xi
  have a9 := shift_meet (yp TailH200JointFive.i) 0 (xp p9) 9 (by decide +kernel) v (by rw [yp_at];exact yi)
  rw [xp_at] at a9
  have b9 := pay p9 (by decide +kernel) a9
  have h28 := shift_meet (yp p9) 7 s28 0 (by decide +kernel) v (by rw [yp_at];exact b9)
  have h31 := shift_meet s28 10 s31 10 (by decide +kernel) v h28
  rw [show s31=yp root by decide +kernel,yp_at] at h31
  exact h31
end TailH200JointThree
