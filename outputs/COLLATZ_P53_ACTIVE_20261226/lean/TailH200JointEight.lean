import TailH200L5ReverseV3
namespace TailH200JointEight
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointBypass
open TailH200CommonCenter (l5)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
-- The inverse port is already paid by the fifth state reached before the center.
-- No use of Transfer(l5), nor of Transfer(t), as an induction hypothesis.
theorem jointEight (v outer : Nat) (s : Slack 24576 outer (root.at v))
    (get : Get outer)
    (pay : ∀ p, p ∈ leaves → p≠p6 → p≠p8 → Transfer (p.at v)) :
    Transfer (root.at v) := by
  intro hx
  have h0 : Converges (s0.at v) := by
    rw [show s0=xp root by decide +kernel,xp_at]
    exact hx
  have h1 := shift_meet s0 4 s1 0 (by decide +kernel) v h0
  have a0 := shift_meet s1 0 (xp p0) 7 (by decide +kernel) v h1
  rw [xp_at] at a0
  have b0 := pay p0 (by decide +kernel) (by decide +kernel) (by decide +kernel) a0
  have h2 := shift_meet (yp p0) 7 s2 0 (by decide +kernel) v (by rw [yp_at]; exact b0)
  have a1 := shift_meet s2 0 (xp p1) 11 (by decide +kernel) v h2
  rw [xp_at] at a1
  have b1 := pay p1 (by decide +kernel) (by decide +kernel) (by decide +kernel) a1
  have h3 := shift_meet (yp p1) 11 s3 0 (by decide +kernel) v (by rw [yp_at]; exact b1)
  have a2 := shift_meet s3 0 (xp p2) 19 (by decide +kernel) v h3
  rw [xp_at] at a2
  have b2 := pay p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) a2
  have h4 := shift_meet (yp p2) 19 s4 0 (by decide +kernel) v (by rw [yp_at]; exact b2)
  have a3 := shift_meet s4 0 (xp p3) 18 (by decide +kernel) v h4
  rw [xp_at] at a3
  have b3 := pay p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) a3
  have h5 := shift_meet (yp p3) 18 s5 0 (by decide +kernel) v (by rw [yp_at]; exact b3)
  have center := shift_meet s5 3 s10 7 (by decide +kernel) v h5
  have cq : Converges (TailH200L5ReverseV3.q v) := by
    change Converges (s5.at v)
    exact h5
  have last : Transfer (l5.at v) :=
    (TailH200L5ReverseV3.reversePort v).mpr (fun _ => cq)
  obtain ⟨g6,g8⟩ := TailH200CommonCenter.bridge v outer s get last center
  apply TailH200JointBypass.transfer v _ hx
  intro p hp
  by_cases e6 : p=p6
  · subst p
    exact g6
  by_cases e8 : p=p8
  · subst p
    exact g8
  exact pay p hp e6 e8
end TailH200JointEight
