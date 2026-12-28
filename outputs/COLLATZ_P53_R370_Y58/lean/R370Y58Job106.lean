import R370Y58Finish
import Job106Phase1021Gap3HeightDelta

namespace R370Y58Job106
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted

abbrev Prior := Job106Phase1021Gap3HeightDelta.Updated
abbrev Remaining := R370Y58.Exterior Prior

theorem originResidue (t : Nat) : R370Y58.a.at t % 262144 = 261117 := by
  dsimp [R370Y58.a, Prog.at]
  omega

private theorem supportResidue (v : Nat) :
    NexoPhase1021Gap15Direct.O.at v % 262144 = 29693 := by
  dsimp [NexoPhase1021Gap15Direct.O, Prog.at]
  omega

private theorem supportPhase (v : Nat) :
    NexoPhase1021Gap15Direct.O.at v % 2048 = 1021 := by
  dsimp [NexoPhase1021Gap15Direct.O, Prog.at]
  omega

private theorem addedOrigin (i : Nat)
    (h : Job104Phase1021Gap15EvenDelta.Added i ∨
         Job105Phase1021Gap3ProjectionDelta.Added i ∨
         Job106Phase1021Gap3HeightDelta.Added i) :
    ∃ v, i = NexoPhase1021Gap15Direct.O.at v := by
  rcases h with h | h | h
  · obtain ⟨v, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩
  · obtain ⟨v, _, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩
  · obtain ⟨v, _, _, _, _, _, _, eq, _⟩ := h.1
    exact ⟨v, eq⟩

private theorem priorCases {i : Nat} (h : Prior i) :
    R370Y58Job103.Prior i ∨ ∃ v, i = NexoPhase1021Gap15Direct.O.at v := by
  rcases h with (((h | h) | h) | h)
  · exact .inl h
  · exact .inr (addedOrigin i (.inl h))
  · exact .inr (addedOrigin i (.inr (.inl h)))
  · exact .inr (addedOrigin i (.inr (.inr h)))

theorem originFresh (t : Nat) : LiveNow (R370Y58.a.at t) ∧ ¬Prior (R370Y58.a.at t) := by
  have old := R370Y58Finish.originFresh t
  refine ⟨old.1, ?_⟩
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact old.2 hit
  · have h := originResidue t
    rw [eq, supportResidue] at h
    contradiction

theorem sourceRetained (t : Nat) : ¬Prior (R370Y58.j.at t) := by
  intro hit
  rcases priorCases hit with hit | ⟨v, eq⟩
  · exact R370Y58Finish.sourceRetained t hit
  · have h := R370Y58.jPhase t
    rw [eq, supportPhase] at h
    contradiction

theorem remaining_iff : Job106Phase1021Gap3HeightDelta.RemainingCandidateLocal ↔ Remaining :=
  R370Y58.remaining_iff Prior R370Y58.sourceLive sourceRetained

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ R370Y58.Updated Prior i) ↔ R370Y58.Cut i :=
  R370Y58.delta_iff Prior originFresh i

theorem witness :
    LiveNow 41589053708906265597 ∧ ¬Prior 41589053708906265597 ∧
      R370Y58.Updated Prior 41589053708906265597 :=
  (exact_delta _).mpr ⟨0, rfl⟩

end R370Y58Job106
