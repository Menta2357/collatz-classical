import TailCounterexampleOrigin
import NexoRegion
namespace TailRankCounterexample
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get Candidate)
open CentralBridge (LiveNow)
open Q19Second (org)
open P53Balance (NewDown newRank weights522)
set_option maxHeartbeats 1500000

theorem weightBound (j : Nat) : AutoRank.wt weights522 j ≤ 2^40 := by
  have b := AutoRank.upper weights522 0 1 j
  simp only [Nat.one_mul,Nat.zero_add] at b
  exact Nat.le_trans b (by decide +kernel)

-- NexoRegion's existing quantitative implication, not a new convergence assumption.
theorem failedTransfer (n : Nat) (pos : 0<n) (bad : ¬ Converges n) :
    ∃ j, j<171*(n+1) ∧ ¬Transfer j := by
  by_cases hit : ∃ j, j<171*(n+1) ∧ ¬Transfer j
  · exact hit
  · exfalso
    apply bad
    exact CollatzCharacterBridge.NexoRegion.converges_of_le
      (v:=171*(n+1)) (fun j hj => Classical.byContradiction (fun h => hit ⟨j,hj,h⟩))
      n pos (Nat.le_refl _)

theorem lowerPrice (t H d j : Nat) (hh : 200≤H) (hd : 0<d)
    (line : OriginJ5.RealLine t H d) (hj : j<171*(3^101*d-1+1)) :
    NewDown (org t) j := by
  have b := OriginJ5.scale t
  unfold OriginJ5.RealLine at line
  rw [←line] at b
  have hp := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) hh)
  change 2^200*d≤2^H*d at hp
  have wj := Nat.mul_le_mul_right (2*j+1) (weightBound j)
  have wo := Nat.mul_le_mul_right (2*org t+1)
    (AutoRank.baseBound (fun g => decide (org t%g.m=g.r)) weights522)
  change 1*(2*org t+1)≤AutoRank.wt weights522 (org t)*(2*org t+1) at wo
  rw [Nat.one_mul] at wo
  unfold NewDown newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 wj)
    (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 729 wo))

-- Properly a smaller failed transfer, but may be in an old exclusion.
theorem lowerBad (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (org t)) (bad : ¬Transfer (org t)) :
    ∃ j, NewDown (org t) j ∧ ¬Transfer j ∧ (¬LiveNow j ∨ Candidate j) := by
  have nbad : ¬Converges (3^101*d-1) := fun c =>
    bad (TailCounterexampleOrigin.transferFromSmall t H d hh even hd line get c)
  obtain ⟨j,hj,bj⟩ := failedTransfer (3^101*d-1) (by omega) nbad
  have down := lowerPrice t H d j hh hd line hj
  refine ⟨j,down,bj,?_⟩
  by_cases live : LiveNow j
  · exact Or.inr (Classical.byContradiction (fun nc => bj (get j live nc down)))
  · exact Or.inl live

-- A genuine global-rank local induction version (stronger premise than Get).
theorem fromAllLower (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (all : ∀ j, NewDown (org t) j → Transfer j) : Transfer (org t) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,down,fail,_⟩ := lowerBad t H d hh even hd line (fun j _ _ h=>all j h) bad
  exact fail (all j down)
#print axioms weightBound
#print axioms failedTransfer
#print axioms lowerPrice
#print axioms lowerBad
#print axioms fromAllLower
end TailRankCounterexample
