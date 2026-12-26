import TailRankCounterexample
namespace TailRankRestoreRecent
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
open Rest28Triple (Get Candidate)
set_option maxHeartbeats 1500000

-- Restore only recent exclusions under the same fixed outer rank.
theorem restore (a : Nat) (get : Get a) :
    ∀ j, LiveNow j → ¬Gate92V7OnMature.Candidate j → NewDown a j → Transfer j := by
  have aux : ∀ r : Nat, ∀ i, newRank i=r → LiveNow i →
      ¬Gate92V7OnMature.Candidate i → NewDown a i → Transfer i := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih i eq live out price
    have lookup (j : Nat) (lj : LiveNow j) (oj : ¬Gate92V7OnMature.Candidate j)
        (down : NewDown i j) : Transfer j := by
      have lt : newRank j<r := by unfold NewDown at down; omega
      have p : NewDown a j := by unfold NewDown at *; omega
      exact ih (newRank j) lt j rfl lj oj p
    by_cases h : Rest28Triple.Extra i
    · obtain ⟨w,g,rfl⟩ := h
      exact Rest28Triple.route w (Rest28Triple.bridge g)
        (fun j lj oj down => lookup j lj (fun old => oj (.inl (.inl (.inl old)))) down)
    by_cases h17 : K17FirstTwo.Extra i
    · have hget : K17FirstTwo.Get i :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl (.inl old))) down
      rcases h17 with (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl,g⟩|⟨n,rfl⟩)|⟨n,rfl⟩
      · exact K17FirstTwo.routeV16 n hget
      · exact K17FirstTwo.routeXH n hget
      · exact K17FirstTwo.routeXHPORT n g hget
      · exact K17FirstTwo.routeXH5 n hget
      · exact K17FirstTwo.routeEARLY146 n hget
    by_cases hJoint : JointK17.Extra i
    · have hget : GateK17Joint.Get i :=
        fun j lj oj down => lookup j lj (fun old => oj (.inl old)) down
      rcases hJoint with ⟨t,rfl,u,rfl⟩|⟨t,rfl,u,rfl⟩
      · exact GateK17Joint.routeNew u hget
      · exact GateK17Joint.routePort u hget
    apply get i live _ price
    rintro (((old|extraJ)|extra17)|extra28)
    · exact out old
    · exact hJoint extraJ
    · exact h17 extra17
    · exact h extra28
  exact fun j lj oj down => aux (newRank j) j rfl lj oj down

-- If the high origin fails, the smaller failure must cross a genuinely older gate.
theorem lowerBad (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    ∃ j, NewDown (Q19Second.org t) j ∧ ¬Transfer j ∧
        (¬LiveNow j ∨ Gate92V7OnMature.Candidate j) := by
  obtain ⟨j,price,fail,_⟩ := TailRankCounterexample.lowerBad t H d hh even hd line get bad
  refine ⟨j,price,fail,?_⟩
  by_cases live : LiveNow j
  · exact Or.inr (Classical.byContradiction (fun out => fail (restore _ get j live out price)))
  · exact Or.inl live
#print axioms restore
#print axioms lowerBad
end TailRankRestoreRecent
