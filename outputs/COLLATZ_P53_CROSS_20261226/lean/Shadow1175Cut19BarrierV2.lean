import ShadowOriented471DyadicGetV2
import ShadowOrientedGetAdmissionWallV2

namespace Shadow1175Cut19BarrierV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522 newRank)
open JointGate92V7Last22Guard (AvoidGate)
open CentralBridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def root : Prog := ⟨49448809036951,641959232274432⟩
def j : Prog := ⟨10430608156231,135413275557888⟩
def k : Prog := ⟨15645912234347,203119913336832⟩

theorem leafChecks :
    Q19Exact.checkLeaf j ∧ Q19Exact.separate j ∧
    Q19Exact.neq j 167 ∧ Q19Exact.neq j 1021 ∧ AvoidGate j.a j.d := by
  decide +kernel

theorem firstLink (t : Nat) (pay : Transfer (j.at t)) : Transfer (root.at t) := by
  have left := shift_meet (xp root) 20 (xp j) 13 (by decide +kernel) t
  have right := shift_meet (yp j) 13 (yp root) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at left
  rw [yp_at,yp_at] at right
  exact fun h => right (pay (left h))

theorem secondLink (t : Nat) (pay : Transfer (k.at t)) : Transfer (root.at t) := by
  have left := shift_meet (xp root) 20 (xp k) 12 (by decide +kernel) t
  have right := shift_meet (yp k) 12 (yp root) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at left
  rw [yp_at,yp_at] at right
  exact fun h => right (pay (left h))

theorem firstTooCostly (t : Nat) : ¬NewDown (root.at t) (j.at t) := by
  have A := AutoRank.upper weights522 root.a root.d t
  have B := AutoRank.lower weights522 j.a j.d t
  have U : AutoRank.high weights522 root.a root.d = 1 := by decide +kernel
  have L : AutoRank.low weights522 j.a j.d = 1 := by decide +kernel
  rw [U] at A
  rw [L] at B
  have upper := Nat.mul_le_mul_right (2*root.at t+1) A
  have lower := Nat.mul_le_mul_right (2*j.at t+1) B
  change newRank (root.at t) ≤ 1*(2*(49448809036951+641959232274432*t)+1) at upper
  change 1*(2*(10430608156231+135413275557888*t)+1) ≤ newRank (j.at t) at lower
  intro down
  unfold NewDown at down
  omega

theorem secondVeto (t : Nat) : ¬LiveNow (k.at t) := by
  intro h
  have h3 := (ShadowOrientedGetAdmissionWallV2.liveNecessary h).2.1
  apply h3
  change (15645912234347+203119913336832*t)%3=2
  omega
end Shadow1175Cut19BarrierV2
