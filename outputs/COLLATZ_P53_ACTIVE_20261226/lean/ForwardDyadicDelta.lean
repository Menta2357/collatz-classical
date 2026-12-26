import Forward471Delta
import ShadowDyadic1037Active

namespace ForwardDyadicDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def Cut1037 (i : Nat) : Prop :=
  ∃ u : Nat, u % 3 = 0 ∧ u % 153055008 ≠ 142464240 ∧ i = 15373 + 16384*u

def Cut1663 (i : Nat) : Prop :=
  ∃ u : Nat, u % 3 = 0 ∧ i = 99967 + 262144*u

def Added (i : Nat) : Prop := Cut1037 i ∨ Cut1663 i
def Updated (i : Nat) : Prop := Forward471Delta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem disjoint (i : Nat) (left : Cut1037 i) (right : Cut1663 i) : False := by
  obtain ⟨u, _, _, hu⟩ := left
  obtain ⟨v, _, hv⟩ := right
  omega

theorem old1037_iff (u : Nat) :
    Forward1037Delta.Added (15373 + 16384*u) ↔ u % 153055008 = 142464240 :=
  ShadowDyadic1037Active.excludedBy1037Iff u

private theorem outside471 {i : Nat} (h : i % 2048 ≠ 471) : ¬Forward471Delta.Added i := by
  rintro ⟨t, rfl⟩
  apply h
  unfold Forward471Delta.a
  omega

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬Forward471Delta.Updated i := by
  rcases added with left | right
  · obtain ⟨u, h, new, rfl⟩ := left
    obtain ⟨live, prior⟩ := ShadowDyadic1037Active.fromSupport u h
    refine ⟨live, ?_⟩
    rintro ((old | original) | row471)
    · exact prior old
    · exact new ((old1037_iff u).mp original)
    · exact outside471 (ShadowDyadic1037Active.freshAgainst471 u) row471
  · obtain ⟨u, h, rfl⟩ := right
    obtain ⟨live, prior⟩ := ShadowDyadic1663Active.fromSupport u h
    have eq : 99967 + 262144*u = ShadowDyadic1663Live.a (u/3) := by
      unfold ShadowDyadic1663Live.a
      omega
    refine ⟨live, ?_⟩
    rintro ((old | ⟨t, original⟩) | row471)
    · exact prior old
    · apply ShadowDyadic1663Active.freshAgainst1037 (u/3)
      rw [← eq, original]
      omega
    · apply outside471 _ row471
      rw [eq]
      exact ShadowDyadic1663Active.freshAgainst471 (u/3)

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  rcases added with left | right
  · obtain ⟨u, _, _, rfl⟩ := left
    exact ShadowDyadic1037Active.transfer u
  · obtain ⟨u, h, rfl⟩ := right
    have eq : 99967 + 262144*u = ShadowDyadic1663Live.a (u/3) := by
      unfold ShadowDyadic1663Live.a
      omega
    rw [eq]
    exact ShadowDyadic1663Active.transfer (u/3)

theorem restore (rem : RemainingCandidateLocal) : Forward471Delta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward471Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward471Delta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward471Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1, (fresh i hit).2, .inr hit⟩

theorem witness1037 : LiveNow 15373 ∧ ¬Forward471Delta.Updated 15373 ∧ Updated 15373 :=
  (exact_delta_after_active _).mpr (.inl ⟨0, by decide, by decide, rfl⟩)

theorem witness1663 : LiveNow 99967 ∧ ¬Forward471Delta.Updated 99967 ∧ Updated 99967 :=
  (exact_delta_after_active _).mpr (.inr ⟨0, by decide, rfl⟩)
end ForwardDyadicDelta
