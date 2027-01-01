import TailTerminalSpike3222Rank
namespace TailSmallOrbitRank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get Candidate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
-- A genuinely smaller failing transfer, without assuming the source is admitted.
theorem transferFailure (a n k : Nat) (pos : 0<n)
    (endpt : orbit (27*a+20) k=n)
    (price : 4096*2^36*(342*(n+1)) < 729*newRank a)
    (bad : ¬ Transfer a) : ∃ j, NewDown a j ∧ ¬Transfer j := by
  have bn : ¬ Converges n := by
    intro cn
    apply bad
    intro _
    apply (converges_shift (27*a+20) k).mp
    rw [endpt]
    exact cn
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer n pos bn
  refine ⟨j,?_,bj⟩
  have w := Nat.mul_le_mul_right (2*j+1) (TailTerminalSpike3222Rank.weightBound36 j)
  unfold NewDown newRank AutoRank.rank at *
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 w)
  rw [←Nat.mul_assoc]
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (by omega) (by decide)) price

theorem fromAllLower (a n k : Nat) (pos : 0<n)
    (endpt : orbit (27*a+20) k=n)
    (price : 4096*2^36*(342*(n+1)) < 729*newRank a)
    (all : ∀ j, NewDown a j → Transfer j) : Transfer a := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,down,fail⟩ := transferFailure a n k pos endpt price bad
  exact fail (all j down)
theorem outside (a n k outer : Nat) (pos : 0<n)
    (endpt : orbit (27*a+20) k=n)
    (price : 4096*2^36*(342*(n+1)) < 729*newRank a)
    (size : newRank a≤newRank outer) (get : Get outer) (bad : ¬Transfer a) :
    ∃ j, NewDown outer j ∧ ¬Transfer j ∧ (¬LiveNow j ∨ Candidate j) := by
  obtain ⟨j,down,bj⟩ := transferFailure a n k pos endpt price bad
  have D : NewDown outer j := Nat.lt_of_lt_of_le down (Nat.mul_le_mul_left 729 size)
  refine ⟨j,D,bj,?_⟩
  by_cases live : LiveNow j
  · exact Or.inr (Classical.byContradiction (fun nc => bj (get j live nc D)))
  · exact Or.inl live

open TailTerminalWeightBlockers (a1)
def Z : Prog := ⟨9609344,2541865828329⟩
private theorem evenPeel (h d : Nat) : orbit (2^h*d) h=d := by
  induction h with
  | zero => simp [orbit]
  | succ h ih =>
    have step := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) (2^h*d)
    change orbit (0+2*(2^h*d)) 1=0+1*(2^h*d) at step
    simp only [Nat.zero_add,Nat.one_mul] at step
    rw [show 2^(h+1)*d=2*(2^h*d) by rw [Nat.pow_succ]; ac_rfl,
      show h+1=1+h by omega,orbit_add,step,ih]
theorem cut126 (t h d : Nat) (eq : Z.at t=2^h*d) :
    orbit (27*a1.at t+20) (41+h)=d := by
  have e := meet_sound (yp a1) 41 Z 0 (by decide +kernel) t
  rw [yp_at] at e
  change orbit (27*a1.at t+20) 41=Z.at t at e
  rw [orbit_add,e,eq,evenPeel]
theorem price126 (t h d : Nat) (hh : 45≤h) (hd : 0<d)
    (eq : Z.at t=2^h*d) :
    4096*2^36*(342*(d+1)) < 729*newRank (a1.at t) := by
  have sa : 7*Z.at t ≤ a1.at t := by dsimp [a1,Z,Prog.at];omega
  rw [eq] at sa
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  have size := Nat.le_trans (Nat.mul_le_mul_left 7 hp) sa
  rw [←Nat.mul_assoc] at size
  change 246290604621824*d≤a1.at t at size
  have w := Nat.mul_le_mul_right (2*a1.at t+1)
    (AutoRank.baseBound (fun g => decide (a1.at t%g.m=g.r)) weights522)
  rw [Nat.one_mul] at w
  unfold newRank AutoRank.rank
  exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 729 w)
theorem case126 (t h d : Nat) (hh : 45≤h) (hd : 0<d)
    (eq : Z.at t=2^h*d)
    (all : ∀ j, NewDown (a1.at t) j→Transfer j) : Transfer (a1.at t) :=
  fromAllLower _ _ _ hd (cut126 t h d eq) (price126 t h d hh hd eq) all
#print axioms transferFailure
#print axioms fromAllLower
#print axioms outside
#print axioms cut126
#print axioms price126
#print axioms case126
end TailSmallOrbitRank
