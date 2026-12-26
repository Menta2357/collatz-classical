import TailTerminalGap4CollapseSharp
import TailTerminalReverseBudgetSharp
namespace TailTerminalWeightBlockers
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
def a1 : Prog := ⟨74819198,19791209299968⟩
def i1 : Prog := ⟨999843,264479053824⟩
def a2 : Prog := ⟨1353557630,79164837199872⟩
def i2 : Prog := ⟨4522053,264479053824⟩
private theorem blocked (a i : Prog) (t W : Nat)
    (lo : AutoRank.low weights522 i.a i.d = W)
    (hi : AutoRank.high weights522 a.a a.d = 1)
    (bound : 729*(2*a.at t+1) ≤ 4096*(W*(2*i.at t+1))) :
    ¬ NewDown (a.at t) (i.at t) := by
  have l := AutoRank.lower weights522 i.a i.d t
  rw [lo] at l
  have u := AutoRank.upper weights522 a.a a.d t
  rw [hi] at u
  have l' : W*(2*i.at t+1) ≤ newRank (i.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right _ l
  have u' : newRank (a.at t) ≤ 2*a.at t+1 := by
    unfold newRank AutoRank.rank
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*a.at t+1) u
  unfold NewDown
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 729 u')
    (Nat.le_trans bound (Nat.mul_le_mul_left 4096 l')))
theorem noDown1 (t : Nat) : ¬NewDown (a1.at t) (i1.at t) := by
  apply blocked a1 i1 t 17179869184 (by decide +kernel) (by decide +kernel)
  dsimp [a1,i1,Prog.at]; omega
theorem noDown2 (t : Nat) : ¬NewDown (a2.at t) (i2.at t) := by
  apply blocked a2 i2 t 5755 (by decide +kernel) (by decide +kernel)
  dsimp [a2,i2,Prog.at]; omega
theorem reversed1 (t : Nat) :
    Transfer (a1.at t) ↔ (Converges (27*i1.at t+20) → Converges (3*i1.at t+2)) := by
  have L := shift_meet (xp a1) 30 (yp i1) 0 (by decide +kernel) t
  have L' := shift_meet (yp i1) 0 (xp a1) 30 (by decide +kernel) t
  have R := shift_meet (yp a1) 30 (xp i1) 0 (by decide +kernel) t
  have R' := shift_meet (xp i1) 0 (yp a1) 30 (by decide +kernel) t
  rw [xp_at,yp_at] at L L'
  rw [yp_at,xp_at] at R R'
  exact ⟨fun h s => R (h (L' s)),fun h s => R' (h (L s))⟩
theorem reversed2 (t : Nat) :
    Transfer (a2.at t) ↔ (Converges (27*i2.at t+20) → Converges (3*i2.at t+2)) := by
  have L := shift_meet (xp a2) 32 (yp i2) 0 (by decide +kernel) t
  have L' := shift_meet (yp i2) 0 (xp a2) 32 (by decide +kernel) t
  have R := shift_meet (yp a2) 32 (xp i2) 0 (by decide +kernel) t
  have R' := shift_meet (xp i2) 0 (yp a2) 32 (by decide +kernel) t
  rw [xp_at,yp_at] at L L'
  rw [yp_at,xp_at] at R R'
  exact ⟨fun h s => R (h (L' s)),fun h s => R' (h (L s))⟩
def p : Prog := ⟨419,1024⟩
def q : Prog := ⟨99,243⟩
theorem flip (t : Nat) :
    (Converges (27*p.at t+20) → Converges (3*p.at t+2)) ↔ Transfer (q.at t) := by
  have L := shift_meet (yp p) 10 (xp q) 0 (by decide +kernel) t
  have L' := shift_meet (xp q) 0 (yp p) 10 (by decide +kernel) t
  have R := shift_meet (xp p) 10 (yp q) 0 (by decide +kernel) t
  have R' := shift_meet (yp q) 0 (xp p) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at L L'
  rw [xp_at,yp_at] at R R'
  exact ⟨fun h s => R (h (L' s)),fun h s => R' (h (L s))⟩
#print axioms noDown1
#print axioms noDown2
#print axioms reversed1
#print axioms reversed2
#print axioms flip
end TailTerminalWeightBlockers
