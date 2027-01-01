import TailSmallOrbitSlack
namespace TailSmallOrbitPrior
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted Frontier2047HostPartition
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailHighVecinosScope (Obstruction nonStock descend AllP28 Early1563 Handled1917 EarlyAdmit)
set_option maxHeartbeats 1500000
def PriorFailure (B outer : Nat) : Prop :=
  ∃ j, Slack B outer j ∧ ¬Transfer j ∧
    ¬CollatzResidualBase0Rank0A11Favorable.PriorAdmitted j ∧ ¬16384 ∣ j+2

theorem priorBoundary (B outer : Nat) (hb : 1073741824≤B) (o : Obstruction B outer) :
    PriorFailure B outer := by
  obtain ⟨j,slack,fail,stock,p28,early,excl⟩ := nonStock B outer hb o
  refine ⟨j,slack,fail,?_,fun h => excl (Or.inr (Or.inr h))⟩
  intro prior
  have oldExcl : ¬(TailCut34All.Cut j ∨ A1563R38.Hit j ∨ A1563Clock.Hit j ∨ A797Prelude.Phase797 j ∨ CollatzResidualBase0Rank0A111431.Hit j ∨ A11OrderedRestoration.Row1387 j ∨ Handled1917 j) := fun h => excl (Or.inl h)
  have noEarly : ¬EarlyAdmit j := fun h => excl (Or.inr h)
  have noFavor : ¬CollatzResidualBase0Rank0A11Favorable.Removed j := fun h => fail (CollatzResidualBase0Rank0A11Favorable.transferRemoved h)
  have admitted : A11OrderedRestoration.Admitted j :=
    ⟨prior,noFavor,fun h => noEarly (Or.inl (Or.inl h)),fun h => noEarly (Or.inl (Or.inr (Or.inl h))),fun h => noEarly (Or.inl (Or.inr (Or.inr h))),fun h => oldExcl (Or.inr (Or.inl h))⟩
  apply stock
  refine ⟨admitted,?_⟩
  intro h
  change CollatzResidualBase0Rank0A1563P28Q37.Old j ∨ CollatzResidualBase0Rank0A1563P28Q37.Added j at h
  rcases h with (((core | (((clock | r47) | h4) | r36)) | (p34 | j33)) | j49) | (p28old | q37)
  · rcases core with ((h1431 | (h1917 | h1387)) | h797)
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1431)))))
    · apply oldExcl
      right; right; right; right; right; right
      have eq : j=A7971917.rowA (j/2048) := by unfold A11OrderedRestoration.Row1917 at h1917; unfold A7971917.rowA; omega
      refine ⟨j/2048,eq,Or.inr ?_⟩
      intro mod1
      have helig := admitted.1.2.1.1
      apply helig
      apply Nat.dvd_of_mod_eq_zero
      rw [eq]
      unfold A7971917.rowA
      omega
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1387))))))
    · exact oldExcl (Or.inr (Or.inr (Or.inr (Or.inl h797))))
  · exact oldExcl (Or.inr (Or.inr (Or.inl clock)))
  · exact early (Or.inr (Or.inr (Or.inr r47)))
  · exact oldExcl (Or.inl (A1563Cut34.includesFamily (A1563Cut36.includesFamily h4)))
  · exact oldExcl (Or.inl (A1563Cut34.includesFamily r36))
  · exact oldExcl (Or.inl p34)
  · exact early (Or.inr (Or.inr (Or.inl j33)))
  · exact early (Or.inr (Or.inl j49))
  · obtain ⟨n,k,e,eq,hh,he,_⟩ := p28old
    exact p28 ⟨n,k,e,eq,hh,he⟩
  · exact early (Or.inl q37)


theorem fromSlack (B outer j : Nat) (hb : 1073741824≤B)
    (get : Get outer) (s : Slack B outer j) (bad : ¬Transfer j) : PriorFailure B outer :=
  priorBoundary B outer hb (descend B outer (by omega) (by omega) get j s bad)

theorem case3222 (t h k d outer : Nat) (hd : 0<d) (hh : 36+k≤h) (hk : 30≤k)
    (eq : TailTerminalSpike3222Wall.S.at t=2^h*d)
    (size : newRank (TailTerminalSpike3222Wall.A.at t)≤newRank outer)
    (get : Get outer) (bad : ¬Transfer (TailTerminalSpike3222Wall.A.at t)) :
    PriorFailure (2^k) outer := by
  obtain ⟨j,s,b⟩ := TailSmallOrbitSlack.case3222 t h k d outer hd hh eq size bad
  exact fromSlack _ _ j (by
    exact Nat.pow_le_pow_right (by decide : 0<2) hk) get s b

theorem case126 (t h k d outer : Nat) (hd : 0<d) (hh : 45+k≤h) (hk : 30≤k)
    (eq : TailSmallOrbitRank.Z.at t=2^h*d)
    (size : newRank (TailTerminalWeightBlockers.a1.at t)≤newRank outer)
    (get : Get outer) (bad : ¬Transfer (TailTerminalWeightBlockers.a1.at t)) :
    PriorFailure (2^k) outer := by
  obtain ⟨j,s,b⟩ := TailSmallOrbitSlack.case126 t h k d outer hd hh eq size bad
  exact fromSlack _ _ j (by
    exact Nat.pow_le_pow_right (by decide : 0<2) hk) get s b
#print axioms priorBoundary
#print axioms fromSlack
#print axioms case3222
#print axioms case126
end TailSmallOrbitPrior
