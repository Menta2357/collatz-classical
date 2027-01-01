import R370Y58Core
import Job103Phase1021Gap15Delta

namespace R370Y58Job103
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted

abbrev Prior := Job103Phase1021Gap15Delta.Updated
abbrev Remaining := R370Y58.Exterior Prior

theorem remaining_iff
    (live : ∀ t, LiveNow (R370Y58.j.at t))
    (retained : ∀ t, ¬ Prior (R370Y58.j.at t)) :
    Job103Phase1021Gap15Delta.RemainingCandidateLocal ↔ Remaining :=
  R370Y58.remaining_iff Prior live retained

theorem exact_delta
    (fresh : ∀ t, LiveNow (R370Y58.a.at t) ∧ ¬ Prior (R370Y58.a.at t))
    (i : Nat) :
    (LiveNow i ∧ ¬ Prior i ∧ R370Y58.Updated Prior i) ↔ R370Y58.Cut i :=
  R370Y58.delta_iff Prior fresh i

end R370Y58Job103
