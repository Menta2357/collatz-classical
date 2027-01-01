import Forward1175ThreeDelta
import Shadow1175NeighborV2

namespace Forward1175NeighborDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open Forward1175ThreeDelta (a)

def Selected (u : Nat) : Prop := u % 64 = 41 ∨ u % 64 = 51
def Added (i : Nat) : Prop := ∃ u : Nat, Selected u ∧ i = a u
def Updated (i : Nat) : Prop := Forward1175ThreeDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

private theorem parameter_eq {u v : Nat} (eq : a u = a v) : u = v := by
  unfold a at eq
  omega

theorem separate_from_parent_cut (u : Nat) (chosen : Selected u) :
    ¬Forward1175ThreeDelta.Added (a u) := by
  rintro ⟨v, prior, eq⟩
  have uv := parameter_eq eq
  subst v
  rcases chosen with first | second <;> rcases prior with old1 | old2 | old3 <;> omega

theorem reserved (u : Nat) (h : u % 256 = 19) : ¬Added (a u) := by
  rintro ⟨v, chosen, eq⟩
  have uv := parameter_eq eq
  subst v
  rcases chosen with first | second <;> omega

theorem fresh (u : Nat) (chosen : Selected u) :
    LiveNow (a u) ∧ ¬Forward1175ThreeDelta.Updated (a u) := by
  obtain ⟨live, prior⟩ := Forward1175ThreeDelta.fresh u
  exact ⟨live, fun h => h.elim prior (separate_from_parent_cut u chosen)⟩

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨u, h, rfl⟩ := added
  rcases h with first | second
  · have eq : a u = 24372276526231 + 80244904034304*(1+2*(u/64)) := by
      unfold a
      omega
    rw [eq]
    exact Shadow1175NeighborV2.odd9 (1+2*(u/64)) (by omega)
  · have eq : a u = 49448809036951 + 80244904034304*(1+2*(u/64)) := by
      unfold a
      omega
    rw [eq]
    exact Shadow1175NeighborV2.odd19 (1+2*(u/64)) (by omega)

theorem restore (rem : RemainingCandidateLocal) : Forward1175ThreeDelta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward1175ThreeDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175ThreeDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175ThreeDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨u, chosen, rfl⟩
    exact ⟨(fresh u chosen).1, (fresh u chosen).2, .inr ⟨u, chosen, rfl⟩⟩

theorem witness41 : LiveNow (a 41) ∧ ¬Forward1175ThreeDelta.Updated (a 41) ∧ Updated (a 41) :=
  (exact_delta_after_active _).mpr ⟨41, .inl (by decide), rfl⟩

theorem witness51 : LiveNow (a 51) ∧ ¬Forward1175ThreeDelta.Updated (a 51) ∧ Updated (a 51) :=
  (exact_delta_after_active _).mpr ⟨51, .inr (by decide), rfl⟩
end Forward1175NeighborDelta
