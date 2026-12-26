import ForwardDyadicDelta
import ShadowDyadicAdmissionExactV2

namespace ForwardDyadicComplementDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def Cut1037 (i : Nat) : Prop :=
  ∃ u : Nat, u % 3 = 2 ∧ u % 27 ≠ 11 ∧ i = 15373 + 16384*u

def Cut1663 (i : Nat) : Prop :=
  ∃ u : Nat, u % 3 = 2 ∧ u % 27 ≠ 23 ∧ i = 99967 + 262144*u

def Added (i : Nat) : Prop := Cut1037 i ∨ Cut1663 i
def Updated (i : Nat) : Prop := ForwardDyadicDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem disjoint (i : Nat) (left : Cut1037 i) (right : Cut1663 i) : False := by
  obtain ⟨u, _, _, hu⟩ := left
  obtain ⟨v, _, _, hv⟩ := right
  omega

theorem separate_from_parent_cut (i : Nat) (added : Added i) :
    ¬ForwardDyadicDelta.Added i := by
  rcases added with left | right
  · obtain ⟨u, hu, _, rfl⟩ := left
    rintro (⟨v, hv, _, eq⟩ | ⟨v, _, eq⟩)
    · have uv : u = v := by omega
      omega
    · omega
  · obtain ⟨u, hu, _, rfl⟩ := right
    rintro (⟨v, _, _, eq⟩ | ⟨v, hv, eq⟩)
    · omega
    · have uv : u = v := by omega
      omega

private theorem fromCertificates (i : Nat) (added : Added i) :
    LiveNow i ∧ ¬Forward471Delta.Updated i ∧ Transfer i := by
  have combine (live : LiveNow i) (prior : ¬CompressionDelta.Updated i)
      (row1037 : ¬Forward1037Delta.Added i) (row471 : ¬Forward471Delta.Added i)
      (pay : Transfer i) : LiveNow i ∧ ¬Forward471Delta.Updated i ∧ Transfer i := by
    refine ⟨live, ?_, pay⟩
    rintro ((old | original) | conditional)
    · exact prior old
    · exact row1037 original
    · exact row471 conditional
  rcases added with left | right
  · obtain ⟨u, h, h9, rfl⟩ := left
    obtain ⟨live, prior, row1037, row471, pay⟩ := ShadowDyadic1037Complement.complement u h h9
    exact combine live prior row1037 row471 pay
  · obtain ⟨u, h, h9, rfl⟩ := right
    obtain ⟨live, prior, row1037, row471, pay⟩ := ShadowDyadic1663Complement.complement u h h9
    exact combine live prior row1037 row471 pay

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬ForwardDyadicDelta.Updated i := by
  obtain ⟨live, prior, _⟩ := fromCertificates i added
  exact ⟨live, fun h => h.elim prior (separate_from_parent_cut i added)⟩

theorem paid (i : Nat) (added : Added i) : Transfer i := (fromCertificates i added).2.2

theorem restore (rem : RemainingCandidateLocal) : ForwardDyadicDelta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : ForwardDyadicDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  ForwardDyadicDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬ForwardDyadicDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1, (fresh i hit).2, .inr hit⟩

theorem witness1037 : LiveNow 48141 ∧ ¬ForwardDyadicDelta.Updated 48141 ∧ Updated 48141 :=
  (exact_delta_after_active _).mpr (.inl ⟨2, by decide, by decide, rfl⟩)

theorem witness1663 : LiveNow 624255 ∧ ¬ForwardDyadicDelta.Updated 624255 ∧ Updated 624255 :=
  (exact_delta_after_active _).mpr (.inr ⟨2, by decide, by decide, rfl⟩)
end ForwardDyadicComplementDelta
