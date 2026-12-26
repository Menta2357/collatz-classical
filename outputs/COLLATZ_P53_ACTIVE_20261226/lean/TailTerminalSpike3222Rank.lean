import TailTerminalSpike3222Wall
import TailRankCounterexample
namespace TailTerminalSpike3222Rank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get Candidate)
open TailTerminalSpike3222Wall (A S reverseIff)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem weightBound36 (j : Nat) : AutoRank.wt weights522 j ≤ 2^36 := by
  have b := AutoRank.upper weights522 0 1 j
  simp only [Nat.one_mul,Nat.zero_add] at b
  exact Nat.le_trans b (by decide +kernel)

theorem lowerPrice (t h d j : Nat) (hh : 36≤h) (hd : 0<d)
    (eq : S.at t=2^h*d) (hj : j<171*(d+1)) : NewDown (A.at t) j := by
  have sa : 3000*S.at t≤A.at t := by dsimp [S,A,Prog.at]; omega
  rw [eq] at sa
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  have size := Nat.le_trans (Nat.mul_le_mul_left 3000 hp) sa
  rw [←Nat.mul_assoc] at size
  change 206158430208000*d≤A.at t at size
  have wj := Nat.mul_le_mul_right (2*j+1) (weightBound36 j)
  have wo := Nat.mul_le_mul_right (2*A.at t+1)
    (AutoRank.baseBound (fun g => decide (A.at t%g.m=g.r)) weights522)
  rw [Nat.one_mul] at wo
  change AutoRank.wt weights522 (A.at t) * (2*A.at t+1) ≥ 2*A.at t+1 at wo
  unfold NewDown newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 wj)
    (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 729 wo))
theorem globalFailure (t h d : Nat) (hh : 36≤h) (hd : 0<d)
    (eq : S.at t=2^h*d) (bad : ¬ Transfer (A.at t)) :
    ∃ j, NewDown (A.at t) j ∧ ¬Transfer j := by
  have dbad : ¬Converges d := fun c => bad ((reverseIff t h d hd eq).mpr (fun _=>c))
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer d hd dbad
  exact ⟨j,lowerPrice t h d j hh hd eq hj,bj⟩
theorem fromAllLower (t h d : Nat) (hh : 36≤h) (hd : 0<d)
    (eq : S.at t=2^h*d)
    (all : ∀ j, NewDown (A.at t) j → Transfer j) : Transfer (A.at t) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,down,fail⟩ := globalFailure t h d hh hd eq bad
  exact fail (all j down)
theorem outside (t h d outer : Nat) (hh : 36≤h) (hd : 0<d)
    (eq : S.at t=2^h*d) (size : newRank (A.at t)≤newRank outer)
    (get : Get outer) (bad : ¬Transfer (A.at t)) :
    ∃ j, NewDown outer j ∧ ¬Transfer j ∧ (¬LiveNow j ∨ Candidate j) := by
  obtain ⟨j,down,bj⟩ := globalFailure t h d hh hd eq bad
  have D : NewDown outer j := Nat.lt_of_lt_of_le down (Nat.mul_le_mul_left 729 size)
  refine ⟨j,D,bj,?_⟩
  by_cases live : LiveNow j
  · exact Or.inr (Classical.byContradiction (fun nc => bj (get j live nc D)))
  · exact Or.inl live
#print axioms weightBound36
#print axioms lowerPrice
#print axioms globalFailure
#print axioms fromAllLower
#print axioms outside
end TailTerminalSpike3222Rank
