import ShadowDyadicAdmissionExactV2
import ShadowDyadic471ActiveV2

namespace ShadowDyadic471AdmissionExactV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted

theorem liveIff (u : Nat) :
    LiveNow (188887+524288*u) ↔ u%3≠2 ∧ u%27≠7 := by
  constructor
  · intro l
    refine ⟨?_,?_⟩
    · intro h
      have need := (ShadowOrientedGetAdmissionWallV2.liveNecessary l).2.1
      exact need (by omega)
    · intro h
      exact ShadowDyadicAdmissionExactV2.historicalVeto (by omega) l
  · rintro ⟨h3,h54⟩
    exact (ShadowDyadic471ActiveV2.fresh u (by unfold ShadowDyadic471LiveV2.a; omega)
      (by unfold ShadowDyadic471LiveV2.a; omega)).1

theorem liveOutsideOriginalIff (u : Nat) :
    (LiveNow (188887+524288*u) ∧
      ¬∃ t : Nat, 188887+524288*u=1237946393047+2507653251072*t) ↔
      (u%3≠2 ∧ u%27≠7) ∧ u%4782969≠2361195 := by
  rw [liveIff, ShadowDyadic471ActiveV2.original471Iff]

theorem witness :
    LiveNow 188887 ∧ ¬CompressionDelta.Updated 188887 ∧
      (¬∃ t : Nat, 188887=2334134123533+2507653251072*t) ∧
      (¬∃ t : Nat, 188887=1237946393047+2507653251072*t) ∧
      (¬∃ v : Nat, 188887=15373+16384*v) ∧
      (¬∃ v : Nat, 188887=99967+262144*v) ∧
      (Rest28Triple.Get 188887 → Transfer 188887) := by
  simpa only [Nat.mul_zero,Nat.add_zero] using
    (ShadowDyadic471ActiveV2.net 0 (by decide) (by decide) (by decide))
end ShadowDyadic471AdmissionExactV2
