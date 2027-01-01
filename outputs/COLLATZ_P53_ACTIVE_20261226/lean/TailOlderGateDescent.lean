import TailMatureBounded
namespace TailOlderGateDescent
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
open Rest28Triple (Get Candidate)
open TailMatureBounded (AllLive)
set_option maxHeartbeats 1500000

def Handled (i : Nat) : Prop :=
  Rest28Triple.Extra i ∨ K17FirstTwo.Extra i ∨ JointK17.Extra i ∨
  J22Rest20Phase33FiveLeaf.Proposed i ∨ J22Rest28Phase33Q64.Proposed i ∨ Gate92V7Ranked.RankedCut i

theorem step (i : Nat) (live : LiveNow i) (h : Handled i) (get : AllLive i) : Transfer i := by
  rcases h with extra28|extra17|extraJ|m20|m28|ranked
  · obtain ⟨w,g,rfl⟩ := extra28
    exact Rest28Triple.route w (Rest28Triple.bridge g) (fun j lj _ down => get j lj down)
  · have hget : K17FirstTwo.Get i := fun j lj _ down => get j lj down
    rcases extra17 with (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl,g⟩|⟨n,rfl⟩)|⟨n,rfl⟩
    · exact K17FirstTwo.routeV16 n hget
    · exact K17FirstTwo.routeXH n hget
    · exact K17FirstTwo.routeXHPORT n g hget
    · exact K17FirstTwo.routeXH5 n hget
    · exact K17FirstTwo.routeEARLY146 n hget
  · have hget : GateK17Joint.Get i := fun j lj _ down => get j lj down
    rcases extraJ with ⟨t,rfl,u,rfl⟩|⟨t,rfl,u,rfl⟩
    · exact GateK17Joint.routeNew u hget
    · exact GateK17Joint.routePort u hget
  · exact TailMatureBounded.restore i (.inl m20) get
  · exact TailMatureBounded.restore i (.inr m28) get
  · rcases ranked with s|r
    · exact Gate92V7Ranked.SixGateCalls.localSolved i s live (SixGate.fresh i s).2
        (fun j lj _ down _ => get j lj down)
    · exact Gate92V7Ranked.RankGateCalls.localSolved i r live (RankGate.fresh i r).2
        (fun j lj _ down _ => get j lj down)

def Obstruction (a : Nat) : Prop := ∃ j, LiveNow j ∧ NewDown a j ∧
  ¬Transfer j ∧ Gate92V7OnMature.Candidate j ∧ ¬Handled j

theorem failureToObstruction (a : Nat) (get : Get a) :
    ∀ j, LiveNow j → NewDown a j → ¬Transfer j → Obstruction a := by
  have aux : ∀ r : Nat, ∀ j, newRank j=r → LiveNow j → NewDown a j → ¬Transfer j → Obstruction a := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih j eq live price bad
    by_cases h : Handled j
    · apply Classical.byContradiction
      intro none
      apply bad
      exact step j live h (fun k lk down => Classical.byContradiction (fun fail => none
        (ih _ (by unfold NewDown at down; omega) k rfl lk (by unfold NewDown at *; omega) fail)))
    · have old : Gate92V7OnMature.Candidate j := by
        apply Classical.byContradiction
        intro no
        exact bad (TailRankRestoreRecent.restore a get j live no price)
      exact ⟨j,live,price,bad,old,h⟩
  exact fun j l p b => aux _ j rfl l p b

theorem lowerBad (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    Obstruction (Q19Second.org t) ∨ ∃ j, NewDown (Q19Second.org t) j ∧ ¬Transfer j ∧ ¬LiveNow j := by
  obtain ⟨j,price,fail,_⟩ := TailRankCounterexample.lowerBad t H d hh even hd line get bad
  by_cases live : LiveNow j
  · exact Or.inl (failureToObstruction _ get j live price fail)
  · exact Or.inr ⟨j,price,fail,live⟩
#print axioms step
#print axioms failureToObstruction
#print axioms lowerBad
end TailOlderGateDescent
