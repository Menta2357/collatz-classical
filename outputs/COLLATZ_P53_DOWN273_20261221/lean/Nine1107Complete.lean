import NineCRT
import Nueve1107
import GapSixDynamicUnion

namespace Nine1107Complete
open Salida545875 (Pending Restricted)
open CollatzCharacterBridge.CoberturaInverted
open NineCRT (Cut Bin Tri origin)
open Candidate1107Fold (CanPay Rest)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pending (u : Nat) : Pending (origin u) := by
  have eq : origin u = Salida545875.a (2920352 + 8503056 * NineCRT.idx u) := by
    unfold origin Salida545875.a
    omega
  rw [eq]
  exact Salida545875.activeA _

theorem pay : CanPay Cut := by
  intro i hi
  have c := (NineCRT.exactCells i).mp hi
  rcases c with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
  · exact Nueve1107.route_4_3 t
  · exact Nueve1107.route_4_26 t
  · exact Nueve1107.route_4_60 t
  · exact Nueve1107.route_8_3 t
  · exact Nueve1107.route_8_26 t
  · exact Nueve1107.route_8_60 t
  · exact Nueve1107.route_24_3 t
  · exact Nueve1107.route_24_26 t
  · exact Nueve1107.route_24_60 t
  · exact Nueve1107.route_28_3 t
  · exact Nueve1107.route_28_26 t
  · exact Nueve1107.route_28_60 t
  · exact Nueve1107.route_36_3 t
  · exact Nueve1107.route_36_26 t
  · exact Nueve1107.route_36_60 t
  · exact Nueve1107.route_40_3 t
  · exact Nueve1107.route_40_26 t
  · exact Nueve1107.route_40_60 t
  · exact Nueve1107.route_52_3 t
  · exact Nueve1107.route_52_26 t
  · exact Nueve1107.route_52_60 t
  · exact Nueve1107.route_56_3 t
  · exact Nueve1107.route_56_26 t
  · exact Nueve1107.route_56_60 t
  · exact Nueve1107.route_60_3 t
  · exact Nueve1107.route_60_26 t
  · exact Nueve1107.route_60_60 t

theorem nine (u : Nat) (hs : Bin u) (ht : Tri u) :
    Pending (origin u) ∧ (Restricted (origin u) → Transfer (origin u)) :=
  ⟨pending u, pay _ ⟨u,hs,ht,rfl⟩⟩

def RestNine : Prop := ∀ i, Pending i → ¬ Cut i → Transfer i

theorem remaining_iff :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ RestNine := by
  refine ⟨fun h i hp _ => Salida545875.scope.mp h i hp, ?_⟩
  intro ext
  apply Salida545875.scope.mpr
  have all : ∀ n : Nat, ∀ i, P53Balance.newRank i=n → Pending i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih i hR hp
    by_cases h : Cut i
    · apply pay i h
      intro j hj hd
      have low : P53Balance.newRank j<n := by unfold P53Balance.NewDown at hd; omega
      exact ih _ low _ rfl hj
    · exact ext i hp h
  exact fun i hp => all _ _ rfl hp

def Combined (i : Nat) : Prop := GapSixDynamicUnion.Extra i ∨ Cut i

theorem combined_iff :
    CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Rest Combined := by
  apply Candidate1107Fold.iff_remaining
  apply Candidate1107Fold.union _ _ _ pay
  exact (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ (Candidate1107Fold.union _ _ Candidate1107Fold.existing GapFiveUnion.pay) GapFiveAdaptiveUnion.pay) GapFiveTwoUnion.pay) GapFiveLowUnion.pay) GapTripleUnion.pay) GapTripleBypassUnion.pay) GapTripleTransportUnion.pay) GapTripleS8Union.pay) GapTripleGapSixUnion.pay) GapSixDoubleSeedUnion.pay) GapSixDynamicUnion.pay)

end Nine1107Complete
