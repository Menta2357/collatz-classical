import ForwardDyadic471Delta
import ShadowBurda1175Active
import Shadow1175TerminalCompositionV2

namespace Forward1175ThreeDelta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def a (u : Nat) : Nat := 1803397266583 + 2507653251072*u

def Selected (u : Nat) : Prop :=
  u % 16 = 13 ∨ u % 32 = 17 ∨ u % 2048 = 352

def Added (i : Nat) : Prop := ∃ u : Nat, Selected u ∧ i = a u
def Updated (i : Nat) : Prop := ForwardDyadic471Delta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem phase (u : Nat) : a u % 2048 = 1175 := by unfold a; omega

theorem selection_disjoint (u : Nat) :
    ¬(u % 16 = 13 ∧ u % 32 = 17) ∧
    ¬(u % 16 = 13 ∧ u % 2048 = 352) ∧
    ¬(u % 32 = 17 ∧ u % 2048 = 352) := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem fresh (u : Nat) : LiveNow (a u) ∧ ¬ForwardDyadic471Delta.Updated (a u) := by
  obtain ⟨live, compression⟩ := ShadowBurda1175Active.retention (a u) (phase u)
    (by unfold a; omega) (by unfold a; omega)
  have off1037 : ¬∃ v : Nat, a u = 15373 + 16384*v := by
    rintro ⟨v, eq⟩
    unfold a at eq
    omega
  have off1663 : ¬∃ v : Nat, a u = 99967 + 262144*v := by
    rintro ⟨v, eq⟩
    unfold a at eq
    omega
  refine ⟨live, ?_⟩
  rintro (((((old | original1037) | original471) | dyadic) | complement) | wide471)
  · exact compression old
  · obtain ⟨v, eq⟩ := original1037
    unfold a at eq
    omega
  · obtain ⟨v, eq⟩ := original471
    unfold a Forward471Delta.a at eq
    omega
  · rcases dyadic with ⟨v, _, _, eq⟩ | ⟨v, _, eq⟩
    · exact off1037 ⟨v, eq⟩
    · exact off1663 ⟨v, eq⟩
  · rcases complement with ⟨v, _, _, eq⟩ | ⟨v, _, _, eq⟩
    · exact off1037 ⟨v, eq⟩
    · exact off1663 ⟨v, eq⟩
  · obtain ⟨v, _, _, _, eq⟩ := wide471
    unfold a ForwardDyadic471Delta.a at eq
    omega

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨u, h, rfl⟩ := added
  rcases h with first | second | third
  · exact ShadowBurda1175FirstAbsorb.original51 u first
  · exact ShadowBurda1175FirstAbsorb.original97 u second
  · have eq : u = 352 + 2048*(u/2048) := by omega
    rw [eq]
    exact Shadow1175TerminalCompositionV2.newProgression (u/2048)

theorem restore (rem : RemainingCandidateLocal) : ForwardDyadic471Delta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : ForwardDyadic471Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  ForwardDyadic471Delta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬ForwardDyadic471Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨u, chosen, rfl⟩
    exact ⟨(fresh u).1, (fresh u).2, .inr ⟨u, chosen, rfl⟩⟩

theorem witness13 :
    LiveNow (a 13) ∧ ¬ForwardDyadic471Delta.Updated (a 13) ∧ Updated (a 13) :=
  (exact_delta_after_active _).mpr ⟨13, .inl (by decide), rfl⟩

theorem witness17 :
    LiveNow (a 17) ∧ ¬ForwardDyadic471Delta.Updated (a 17) ∧ Updated (a 17) :=
  (exact_delta_after_active _).mpr ⟨17, .inr (.inl (by decide)), rfl⟩

theorem witness352 :
    LiveNow (a 352) ∧ ¬ForwardDyadic471Delta.Updated (a 352) ∧ Updated (a 352) :=
  (exact_delta_after_active _).mpr ⟨352, .inr (.inr (by decide)), rfl⟩
end Forward1175ThreeDelta
