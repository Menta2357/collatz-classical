import Forward1175T24Delta
import Shadow1175Inverse1607

namespace Forward1175V146Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def index (v : Nat) : Nat := Forward1175ThreeDelta.a (Forward1175T24Delta.u (65536*v))
def Added (i : Nat) : Prop := ∃ v : Nat, v % 131072 = 146 ∧ i = index v
def Updated (i : Nat) : Prop := Forward1175T24Delta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem fresh (v : Nat) : LiveNow (index v) ∧ ¬Forward1175T24Delta.Updated (index v) :=
  Forward1175T24Delta.reserved (65536*v) (by omega)

theorem reserved : LiveNow (index 0) ∧ ¬Updated (index 0) := by
  obtain ⟨live, prior⟩ := fresh 0
  refine ⟨live, ?_⟩
  rintro (old | ⟨v, h, eq⟩)
  · exact prior old
  · have zero : v = 0 := by
      unfold index Forward1175ThreeDelta.a Forward1175T24Delta.u at eq
      omega
    omega

theorem paid (i : Nat) (added : Added i) : Transfer i := by
  obtain ⟨v, h, rfl⟩ := added
  have eq : v = 146 + 131072*(v/131072) := by omega
  unfold index
  rw [eq]
  exact Shadow1175Inverse1607.transfer _ (Shadow1175Inverse1607.liftedSample (v/131072))

theorem restore (rem : RemainingCandidateLocal) : Forward1175T24Delta.RemainingCandidateLocal := by
  intro i live prior
  by_cases hit : Added i
  · exact paid i hit
  · exact rem i live (fun h => h.elim prior hit)

theorem after_active : Forward1175T24Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Forward1175T24Delta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Forward1175T24Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · rintro ⟨v, chosen, rfl⟩
    exact ⟨(fresh v).1, (fresh v).2, .inr ⟨v, chosen, rfl⟩⟩

theorem witness146 : LiveNow 6142430325414036667543 ∧
    ¬Forward1175T24Delta.Updated 6142430325414036667543 ∧ Updated 6142430325414036667543 :=
  (exact_delta_after_active _).mpr ⟨146, by decide, rfl⟩
end Forward1175V146Delta
