import TailH200JointEight
namespace TailH200JointFive
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
set_option maxHeartbeats 1500000
def retained : List Prog := [p0,p1,p2,p3,p9]
abbrev i := TailH200P8Admission.p
theorem paidI (v outer : Nat) (s : Slack 3 outer (root.at v)) (get : Get outer) :
    Transfer (i.at v) := by
  have H := AutoRank.upper weights522 i.a i.d v
  rw [show AutoRank.high weights522 i.a i.d=1 by decide +kernel] at H
  have wi : newRank (i.at v)≤2*i.at v+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*i.at v+1) H
  have wr : 2*root.at v+1≤newRank (root.at v) := by
    have H := Nat.mul_le_mul_right (2*root.at v+1)
      (AutoRank.baseBound (fun g => decide (root.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have size : 2*i.at v+1≤3*(2*root.at v+1) := by dsimp [i,TailH200P8Admission.p,root,Prog.at];omega
  have price := Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 3 wr))
  apply Q19Exact.payExact TailH200P8Admission.ok TailH200P8Admission.sep
    (TailBudget.payDetour 3 outer (root.at v) (i.at v) s price)
    (TailH200P8Admission.off v) TailH200P8Admission.gate get
theorem jointFive (v outer : Nat) (s : Slack 3 outer (root.at v)) (get : Get outer)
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
  have a1 := shift_meet s2 0 (xp p1) 11 (by decide +kernel) v h2
  rw [xp_at] at a1
  have b1 := pay p1 (by decide +kernel) a1
  have h3 := shift_meet (yp p1) 11 s3 0 (by decide +kernel) v (by rw [yp_at]; exact b1)
  have a2 := shift_meet s3 0 (xp p2) 19 (by decide +kernel) v h3
  rw [xp_at] at a2
  have b2 := pay p2 (by decide +kernel) a2
  have h4 := shift_meet (yp p2) 19 s4 0 (by decide +kernel) v (by rw [yp_at]; exact b2)
  have a3 := shift_meet s4 0 (xp p3) 18 (by decide +kernel) v h4
  rw [xp_at] at a3
  have b3 := pay p3 (by decide +kernel) a3
  have h5 := shift_meet (yp p3) 18 s5 0 (by decide +kernel) v (by rw [yp_at]; exact b3)
  have xi := shift_meet s5 0 (xp i) 2 (by decide +kernel) v h5
  rw [xp_at] at xi
  have yi := paidI v outer s get xi
  have a9 := shift_meet (yp i) 0 (xp p9) 9 (by decide +kernel) v (by rw [yp_at];exact yi)
  rw [xp_at] at a9
  have b9 := pay p9 (by decide +kernel) a9
  have h28 := shift_meet (yp p9) 7 s28 0 (by decide +kernel) v (by rw [yp_at];exact b9)
  have h31 := shift_meet s28 10 s31 10 (by decide +kernel) v h28
  rw [show s31=yp root by decide +kernel,yp_at] at h31
  exact h31
end TailH200JointFive
