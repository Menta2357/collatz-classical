import TailSmallOrbitPrior
namespace TailSmallOrbitFrontier
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted Frontier2047HostPartition
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open VecinosResiduals
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def Wall (j : Nat) : Prop :=
  j%2=0 ∨ j%3=2 ∨ j%8192=8191 ∨ j%32=15 ∨ j%196608=45 ∨
  j%128=103 ∨ j%54=9 ∨ j%2048=1585
theorem wall (j : Nat) (bad : ¬Transfer j)
    (prior : ¬CollatzResidualBase0Rank0A11Favorable.PriorAdmitted j) : Wall j := by
  apply Classical.byContradiction
  intro no
  simp only [Wall,not_or] at no
  obtain ⟨odd,h3,h8192,h15,h45,h103,h54,h58⟩ := no
  have E : Eligible0 j := by
    refine ⟨?_,?_,?_⟩
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h3 (by omega)
    · intro d
      have m := Nat.mod_eq_zero_of_dvd d
      exact h8192 (by omega)
    · exact fun g => bad (P53Flex.neighborTransfer g)
  have direct : ¬Base0Direct27.Direct j := fun h => bad (Base0Direct27.transfer j h)
  exact prior (A7971387.priorNo54 j (by omega) E h15 direct h45 h103 h54
    (fun h => h58 (P53Three.removed58Exact h)))

def Boundary (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧ Wall j ∧ ¬16384 ∣ j+2

theorem finiteBoundary (B outer : Nat) (h : TailSmallOrbitPrior.PriorFailure B outer) :
    Boundary B outer := by
  obtain ⟨j,s,b,p,d⟩ := h
  exact ⟨j,s,b,wall j b p,d⟩

theorem case3222 (t h k d outer : Nat) (hd : 0<d) (hh : 36+k≤h) (hk : 30≤k)
    (eq : TailTerminalSpike3222Wall.S.at t=2^h*d)
    (size : newRank (TailTerminalSpike3222Wall.A.at t)≤newRank outer)
    (get : Get outer) (bad : ¬Transfer (TailTerminalSpike3222Wall.A.at t)) :
    Boundary (2^k) outer :=
  finiteBoundary _ _ (TailSmallOrbitPrior.case3222 t h k d outer hd hh hk eq size get bad)

theorem case126 (t h k d outer : Nat) (hd : 0<d) (hh : 45+k≤h) (hk : 30≤k)
    (eq : TailSmallOrbitRank.Z.at t=2^h*d)
    (size : newRank (TailTerminalWeightBlockers.a1.at t)≤newRank outer)
    (get : Get outer) (bad : ¬Transfer (TailTerminalWeightBlockers.a1.at t)) :
    Boundary (2^k) outer :=
  finiteBoundary _ _ (TailSmallOrbitPrior.case126 t h k d outer hd hh hk eq size get bad)
#print axioms wall
#print axioms finiteBoundary
#print axioms case3222
#print axioms case126
end TailSmallOrbitFrontier
