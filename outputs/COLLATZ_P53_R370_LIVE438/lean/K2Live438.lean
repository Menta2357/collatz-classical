import R370Live322Sync438
import K2Live322Fresh

namespace K2Live438
set_option exponentiation.threshold 2048
open CentralBridge (Rest LiveNow)
open CollatzCharacterBridge.CoberturaInverted
open R370Live322Sync438 (I)

abbrev Prior := K2Composite.Next
def Added (i : Nat) := ∃ t : Nat, i=I t
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated

theorem everyFresh (t : Nat) : LiveNow (I t) ∧ ¬Prior (I t) :=
  K2Live322Fresh.fresh t

theorem pay (i : Nat) (hit : Added i) : Transfer i := by
  obtain ⟨t,rfl⟩ := hit
  exact R370Live322Sync438.transfer t

theorem preserve_all_cuts (i : Nat) (old : Prior i) : Updated i := .inl old

theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,o,old|hit⟩
    · exact (o old).elim
    · exact hit
  · rintro ⟨t,rfl⟩
    exact ⟨(everyFresh t).1,(everyFresh t).2,.inr ⟨t,rfl⟩⟩

theorem residual_iff (i : Nat) : (LiveNow i ∧ ¬Updated i) ↔
    (LiveNow i ∧ ¬K2Composite.Next i) ∧ ¬Added i :=
  ⟨fun h => ⟨⟨h.1,fun a => h.2 (.inl a)⟩,fun a => h.2 (.inr a)⟩,
   fun h => ⟨h.1.1,fun a => a.elim h.1.2 h.2⟩⟩

theorem restore (rem : Remaining) : K2Composite.Residual := by
  intro i l o
  by_cases a : Added i
  · exact pay i a
  · exact rem i l (fun e => e.elim o a)

theorem remaining_iff : K2Composite.Residual ↔ Remaining :=
  ⟨fun rem i l o => rem i l (fun a => o (.inl a)),restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Composite.convergence.trans remaining_iff

theorem witness : LiveNow (I 0) ∧ ¬K2Composite.Next (I 0) ∧ Updated (I 0) :=
  (exact_delta _).mpr ⟨0,rfl⟩
end K2Live438
