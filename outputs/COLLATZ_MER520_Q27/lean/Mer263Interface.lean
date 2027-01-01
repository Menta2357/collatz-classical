import CentralBridge

namespace Mer263
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer)

variable (P : Nat → Prop) (A J : Nat → Nat)

def Added (x : Nat) : Prop := ∃ t, x = A t
def Updated (x : Nat) : Prop := P x ∨ Added A x
def Remaining : Prop := Rest (Updated P A)

theorem exact_delta (fresh : ∀ t, LiveNow (A t) ∧ ¬ P (A t)) (x : Nat) :
    (LiveNow x ∧ ¬ P x ∧ Updated P A x) ↔ Added A x := by
  constructor
  · exact fun ⟨_,off,h⟩ => h.resolve_left off
  · rintro ⟨t,rfl⟩
    exact ⟨(fresh t).1,(fresh t).2,.inr ⟨t,rfl⟩⟩

theorem pay
    (route : ∀ t, Transfer (J t) → Transfer (A t))
    (retained : ∀ t, LiveNow (J t) ∧ ¬ P (J t))
    (separate : ∀ t s, J t ≠ A s)
    (rem : Remaining P A) (t : Nat) : Transfer (A t) := by
  apply route t
  apply rem (J t) (retained t).1
  rintro (old | ⟨s,e⟩)
  · exact (retained t).2 old
  · exact separate t s e

theorem restore
    (route : ∀ t, Transfer (J t) → Transfer (A t))
    (retained : ∀ t, LiveNow (J t) ∧ ¬ P (J t))
    (separate : ∀ t s, J t ≠ A s)
    (rem : Remaining P A) : Rest P := by
  intro x live off
  by_cases h : Added A x
  · obtain ⟨t,rfl⟩ := h
    exact pay P A J route retained separate rem t
  · exact rem x live (fun e => e.elim off h)

theorem remaining_iff
    (route : ∀ t, Transfer (J t) → Transfer (A t))
    (retained : ∀ t, LiveNow (J t) ∧ ¬ P (J t))
    (separate : ∀ t s, J t ≠ A s) :
    Rest P ↔ Remaining P A :=
  ⟨fun rem x live off => rem x live (fun h => off (.inl h)),
   restore P A J route retained separate⟩

theorem certificate
    (route : ∀ t, Transfer (J t) → Transfer (A t))
    (retained : ∀ t, LiveNow (J t) ∧ ¬ P (J t))
    (separate : ∀ t s, J t ≠ A s)
    (fresh : ∀ t, LiveNow (A t) ∧ ¬ P (A t)) :
    (Rest P ↔ Remaining P A) ∧
    (∀ x, (LiveNow x ∧ ¬ P x ∧ Updated P A x) ↔ Added A x) :=
  ⟨remaining_iff P A J route retained separate, exact_delta P A fresh⟩

end Mer263
