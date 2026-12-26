import TailOlderGateDescent
import TailMature167Bounded
namespace TailGateExtend
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank)
open Rest28Triple (Get Candidate)
open TailMatureBounded (AllLive)
set_option maxHeartbeats 1500000

def Solves (P : Nat→Prop) : Prop := ∀ i, LiveNow i → P i → AllLive i → Transfer i
def Obstruction (P : Nat→Prop) (a : Nat) : Prop :=
  ∃ j, LiveNow j ∧ NewDown a j ∧ ¬Transfer j ∧ Gate92V7OnMature.Candidate j ∧ ¬P j

theorem union (P Q : Nat→Prop) (hp : Solves P) (hq : Solves Q) :
    Solves (fun i => P i ∨ Q i) := by
  intro i live h get
  exact h.elim (fun p=>hp i live p get) (fun q=>hq i live q get)

theorem descend (P : Nat→Prop) (solve : Solves P) (a : Nat) (get : Get a) :
    ∀ j, LiveNow j → NewDown a j → ¬Transfer j → Obstruction P a := by
  have aux : ∀ r : Nat, ∀ j, newRank j=r → LiveNow j → NewDown a j → ¬Transfer j → Obstruction P a := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih j eq live price bad
    by_cases h : P j
    · apply Classical.byContradiction
      intro none
      apply bad
      exact solve j live h (fun k lk down => Classical.byContradiction (fun fail=>none
        (ih _ (by unfold NewDown at down; omega) k rfl lk (by unfold NewDown at *; omega) fail)))
    · have old : Gate92V7OnMature.Candidate j := by
        apply Classical.byContradiction
        intro no
        exact bad (TailRankRestoreRecent.restore a get j live no price)
      exact ⟨j,live,price,bad,old,h⟩
  exact fun j l p b=>aux _ j rfl l p b

theorem reduce (P : Nat→Prop) (solve : Solves P) (t H d : Nat) (hh : 200≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    Obstruction P (Q19Second.org t) ∨ ∃ j, NewDown (Q19Second.org t) j ∧ ¬Transfer j ∧ ¬LiveNow j := by
  obtain ⟨j,price,fail,_⟩ := TailRankCounterexample.lowerBad t H d hh even hd line get bad
  by_cases live : LiveNow j
  · exact Or.inl (descend P solve _ get j live price fail)
  · exact Or.inr ⟨j,price,fail,live⟩

def Mature (i : Nat) : Prop :=
  TailOlderGateDescent.Handled i ∨ LTwoK17.Union i ∨ J22Rest20Lag3K17Bridge.Proposed i

theorem solveMature : Solves Mature := by
  intro i live h get
  rcases h with earlier|u|lag
  · exact TailOlderGateDescent.step i live earlier get
  · exact TailMature167Bounded.restore i u get
  · obtain ⟨r,w,hr,g,rfl⟩ := lag
    exact J22Rest20Lag3K17Bridge.solve r w hr g (fun j lj _ down=>get j lj down)
#print axioms descend
#print axioms reduce
#print axioms solveMature
end TailGateExtend
