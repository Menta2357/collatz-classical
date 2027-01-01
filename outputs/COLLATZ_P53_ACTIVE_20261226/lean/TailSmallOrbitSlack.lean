import TailSmallOrbitRank
import TailHighVecinosScope
namespace TailSmallOrbitSlack
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem failure (B a n k outer : Nat) (pos : 0<n)
    (endpt : orbit (27*a+20) k=n)
    (price : 4096*B*2^36*(342*(n+1)) <729*newRank outer)
    (bad : ¬Transfer a) : ∃ j, Slack B outer j ∧ ¬Transfer j := by
  have bn : ¬Converges n := by
    intro cn
    apply bad
    intro _
    apply (converges_shift (27*a+20) k).mp
    rw [endpt]
    exact cn
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer n pos bn
  refine ⟨j,?_,bj⟩
  have w := Nat.mul_le_mul_right (2*j+1) (TailTerminalSpike3222Rank.weightBound36 j)
  unfold Slack newRank AutoRank.rank at *
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) w)
  rw [←Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) price
theorem budget (C b h k d a : Nat) (hd : 0<d) (hh : b+k≤h)
    (fit : 4096*2^36*684 <729*2*C*2^b)
    (size : C*(2^h*d)≤a) : 4096*2^k*2^36*(342*(d+1))<729*newRank a := by
  have m := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  have size' := Nat.le_trans (Nat.mul_le_mul_left C m) size
  have low := Nat.mul_le_mul_right (2*a+1) (AutoRank.baseBound (fun g => decide (a%g.m=g.r)) weights522)
  rw [Nat.one_mul] at low
  have pos : 0<2^k*d := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  calc
    4096*2^k*2^36*(342*(d+1))
        = (4096*2^k*2^36*342)*(d+1) := by ac_rfl
    _ ≤ (4096*2^k*2^36*342)*(2*d) := Nat.mul_le_mul_left _ (by omega)
    _ = (4096*2^36*684)*(2^k*d) := by rw [show 684=342*2 by decide];ac_rfl
    _ < (729*2*C*2^b)*(2^k*d) := Nat.mul_lt_mul_of_pos_right fit pos
    _ = 729*2*(C*(2^(b+k)*d)) := by rw [Nat.pow_add];ac_rfl
    _ ≤ 729*2*a := Nat.mul_le_mul_left _ size'
    _ ≤ 729*(2*a+1) := by omega
    _ ≤ 729*newRank a := Nat.mul_le_mul_left _ low

theorem case3222 (t h k d outer : Nat) (hd : 0<d) (hh : 36+k≤h)
    (eq : TailTerminalSpike3222Wall.S.at t=2^h*d)
    (size : newRank (TailTerminalSpike3222Wall.A.at t)≤newRank outer)
    (bad : ¬Transfer (TailTerminalSpike3222Wall.A.at t)) :
    ∃ j, Slack (2^k) outer j ∧ ¬Transfer j := by
  have sa : 3000*TailTerminalSpike3222Wall.S.at t≤TailTerminalSpike3222Wall.A.at t := by
    dsimp [TailTerminalSpike3222Wall.S,TailTerminalSpike3222Wall.A,Prog.at];omega
  rw [eq] at sa
  have p := budget 3000 36 h k d _ hd hh (by decide) sa
  exact failure _ _ _ _ outer hd (TailTerminalSpike3222Wall.normalize t h d hd eq).2
    (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left 729 size)) bad
theorem case126 (t h k d outer : Nat) (hd : 0<d) (hh : 45+k≤h)
    (eq : TailSmallOrbitRank.Z.at t=2^h*d)
    (size : newRank (TailTerminalWeightBlockers.a1.at t)≤newRank outer)
    (bad : ¬Transfer (TailTerminalWeightBlockers.a1.at t)) :
    ∃ j, Slack (2^k) outer j ∧ ¬Transfer j := by
  have sa : 7*TailSmallOrbitRank.Z.at t≤TailTerminalWeightBlockers.a1.at t := by
    dsimp [TailSmallOrbitRank.Z,TailTerminalWeightBlockers.a1,Prog.at];omega
  rw [eq] at sa
  have p := budget 7 45 h k d _ hd hh (by decide) sa
  exact failure _ _ _ _ outer hd (TailSmallOrbitRank.cut126 t h d eq)
    (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left 729 size)) bad

theorem boundary (a n k outer : Nat) (pos : 0<n)
    (endpt : orbit (27*a+20) k=n)
    (price : 4096*1073741824*2^36*(342*(n+1)) <729*newRank outer)
    (get : Get outer) (bad : ¬Transfer a) :
    TailHighVecinosScope.Obstruction 1073741824 outer := by
  obtain ⟨j,s,b⟩ := failure 1073741824 a n k outer pos endpt price bad
  exact TailHighVecinosScope.descend _ _ (by decide) (by decide) get j s b
#print axioms failure
#print axioms budget
#print axioms case3222
#print axioms case126
#print axioms boundary
end TailSmallOrbitSlack
