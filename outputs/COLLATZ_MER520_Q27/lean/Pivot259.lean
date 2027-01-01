import PivotData259
import NexoRegion
import Affine238

namespace Pivot259
open TerrasClock (orbit orbit_add shortcut shortcut_odd)
open CollatzCharacterBridge.CoberturaInverted (X Y Converges converges_shift Transfer)
open CollatzCharacterBridge.CoberturaV4Kernel (IH ih_mono)
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

theorem xHit (k : Nat) : orbit (X (j k)) 286=w k := by
  obtain ⟨odd,eq⟩ := xEquation k
  have step : orbit (X (j k)) 1=2^285*w k := by
    change shortcut (3*j k+2)=_
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ((shortcut_odd odd).trans eq)
  rw [show 286=1+285 by decide,orbit_add,step]
  exact (MCMinimum.pad _ _).1

theorem yHit (k : Nat) : orbit (Y (j k)) 450=Y (i k) := by
  obtain ⟨eqI,eqJ⟩ := yEquation k
  exact (Affine238.inverseAt (by decide : 0<286) eqI eqJ).2

/-- Only indices strictly below 171*(w+1) are used for w. -/
theorem smallW (k : Nat) (prior : IH (bound k)) : Converges (w k) :=
  CollatzCharacterBridge.NexoRegion.converges_of_le prior (w k) (budget k).1 (Nat.le_refl _)

/-- The only additional transfer required after the regional proof is at j. -/
theorem viaPivot (k : Nat) (prior : IH (bound k)) (atJ : Transfer (j k)) :
    Converges (Y (i k)) := by
  have cx : Converges (X (j k)) := by
    apply (converges_shift _ 286).mp
    rw [xHit]
    exact smallW k prior
  have cy : Converges (Y (j k)) := atJ cx
  have moved := (converges_shift (Y (j k)) 450).mpr cy
  rw [yHit] at moved
  exact moved

theorem convergeY (k : Nat) (ih : IH (i k)) : Converges (Y (i k)) := by
  obtain ⟨_,_,low,lt,_⟩ := budget k
  exact viaPivot k (ih_mono ih (Nat.le_of_lt (Nat.lt_trans low lt))) (ih (j k) lt)

theorem family (k : Nat) (ih : ∀ t < i k, Transfer t) :
    Converges (Y (i k)) ∧ Transfer (i k) := by
  have cy := convergeY k ih
  exact ⟨cy,fun _ => cy⟩

end Pivot259
