import NexoReserveShiftedSeedRouter
import R370MidHeightRouterActive
namespace R370ReserveShiftedSeedActive
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoReserveShiftedSeedRouter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Prior := R370MidHeightRouterActive.Updated
def Guard (p : Route) : Prop :=
  p.u<8 ∧ 0<p.V ∧ 0<p.d ∧ p.tx≤133 ∧ p.sx≤133 ∧ p.ty≤133 ∧ p.sy≤133 ∧ Good p
instance (p : Route) : Decidable (Guard p) := by unfold Guard; infer_instance
def Cut (i : Nat) : Prop := ∃ p : Route, Guard p ∧ ∃ v, i=(O p).eval v
def Added (i : Nat) : Prop := LiveNow i ∧ ¬Prior i ∧ Cut i
def Updated (i : Nat) : Prop := Prior i ∨ Cut i
def Remaining : Prop := Rest Updated
theorem payCut (i : Nat) (cut : Cut i) : Transfer i := by
  rcases cut with ⟨p,h,v,rfl⟩
  exact NexoReserveShiftedSeedRouter.pay p v h.2.2.2.2.2.2.2
theorem localPay (i : Nat) (_live : LiveNow i) (old : ¬Prior i) (updated : Updated i)
    (_ih : ∀ j, LiveNow j → ¬Prior j → P53Balance.newRank j < P53Balance.newRank i → Transfer j) : Transfer i := by
  rcases updated with hit | cut
  · exact (old hit).elim
  · exact payCut i cut
theorem remaining_iff : R370MidHeightRouterActive.Remaining ↔ Remaining := by
  constructor
  · exact fun rem i live outside => rem i live (fun hit => outside (.inl hit))
  · intro rem i live old
    by_cases hit : Cut i
    · exact payCut i hit
    · exact rem i live (fun h => h.elim old hit)
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  R370MidHeightRouterActive.convergence_iff_remaining.trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨live,old,hit|cut⟩
    · exact (old hit).elim
    · exact ⟨live,old,cut⟩
  · rintro ⟨live,old,cut⟩
    exact ⟨live,old,.inr cut⟩
#print axioms payCut
#print axioms localPay
#print axioms remaining_iff
#print axioms convergence_iff_remaining
#print axioms exact_delta
end R370ReserveShiftedSeedActive
