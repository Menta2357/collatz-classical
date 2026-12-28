import R370Y58232History
import R370Y58Activation

namespace R370Y58232Active
open CentralBridge Phase85Unweighted

abbrev Prior := R370Y58.Updated R370Y58Job106.Prior
abbrev Remaining := R370Y58232.Exterior Prior

theorem row232 (t : Nat) :
    R370Y58232.a.at t =
      27 * (232 + 243 * (172397481414780773 + 288230376151711744 * t)) := by
  dsimp only [R370Y58232.a, Prog.at]
  omega

private theorem previousOriginResidue (t : Nat) : R370Y58.a.at t % 2187 = 459 := by
  dsimp [R370Y58.a, Prog.at]
  omega

private theorem originResidue (t : Nat) : R370Y58232.a.at t % 2187 = 1890 := by
  dsimp [R370Y58232.a, Prog.at]
  omega

theorem originFresh (t : Nat) :
    LiveNow (R370Y58232.a.at t) ∧ ¬Prior (R370Y58232.a.at t) := by
  have old := R370Y58232Job106.originFresh t
  refine ⟨old.1, ?_⟩
  rintro (hit | ⟨u, eq⟩)
  · exact old.2 hit
  · have h := originResidue t
    rw [eq, previousOriginResidue] at h
    contradiction

theorem sourceRetained (t : Nat) : ¬Prior (R370Y58232.j.at t) := by
  rintro (hit | ⟨u, eq⟩)
  · exact R370Y58232Job106.sourceRetained t hit
  · have h := R370Y58232.jPhase t
    rw [eq, R370Y58.aPhase] at h
    contradiction

theorem remaining_iff : R370Y58Job106.Remaining ↔ Remaining :=
  R370Y58232.remaining_iff Prior R370Y58232.sourceLive sourceRetained

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Prior i ∧ R370Y58232.Updated Prior i) ↔ R370Y58232.Cut i :=
  R370Y58232.delta_iff Prior originFresh i

theorem witness :
    LiveNow 1131099875562376657917 ∧ ¬Prior 1131099875562376657917 ∧
      R370Y58232.Updated Prior 1131099875562376657917 :=
  (exact_delta _).mpr ⟨0, rfl⟩

end R370Y58232Active
