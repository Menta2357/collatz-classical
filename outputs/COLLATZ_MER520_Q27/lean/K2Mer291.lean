import Mer288

namespace K2Mer291
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer273 (I J high a)
open Mer288 (Selected)
open P53Balance (weights522 NewDown)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

abbrev Prior := K2Mer285.Updated
def Added (x : Nat) : Prop := ∃ t, Selected t ∧ x = I (high t)
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem retained (k : Nat) : LiveNow (J k) ∧ ¬Updated (J k) := by
  refine ⟨(K2Mer285.retained k).1, ?_⟩
  rintro (p | ⟨t,_,e⟩)
  · exact (K2Mer285.retained k).2 p
  · exact Mer271.cross81 k (high t) e

theorem auxExcluded (s : Nat) : ¬Added (a s) := by
  rintro ⟨t,_,e⟩
  exact Mer272R.aCross s (high t) e

theorem auxRetained (s : Nat) :
    LiveNow (a (Mer272R.keep s)) ∧ ¬Updated (a (Mer272R.keep s)) := by
  have h := K2Mer285.auxRetained s
  exact ⟨h.1,fun u => u.elim h.2 (auxExcluded _)⟩

theorem price {t : Nat} (h : Selected t) :
    NewDown (I (high t)) (J (high t)) ∧ AutoRank.wt weights522 (I (high t)) = 1 ∧
    AutoRank.wt weights522 (J (high t)) = 1 :=
  ⟨(Mer288.ready h).2.2.1,K2Mer276.weights (high t)⟩

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem fresh {x : Nat} (h : Added x) : LiveNow x ∧ ¬Prior x := by
  obtain ⟨t,sel,rfl⟩ := h
  exact (Mer288.ready sel).1

theorem exact_delta (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ ∃ t, Selected t ∧ x = I (high t) := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · exact fun h => ⟨(fresh h).1,(fresh h).2,.inr h⟩

theorem gain {t : Nat} (h : Selected t) :
    LiveNow (I (high t)) ∧ ¬Prior (I (high t)) ∧ Updated (I (high t)) :=
  (exact_delta _).mpr ⟨t,h,rfl⟩

theorem witness (s : Nat) : Added (I (high (2595+4096*s))) := by
  refine ⟨2595+4096*s,?_,rfl⟩
  unfold Selected
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 2595 < 4096)]
  exact Mer288.need12.2.1

theorem pay (rem : Remaining) {t : Nat} (h : Selected t) : Transfer (I (high t)) :=
  (Mer288.ready h).2.2.2 (rem _ (retained (high t)).1 (retained (high t)).2)

theorem restore (rem : Remaining) : K2Mer285.Remaining := by
  intro x live off
  by_cases cut : Added x
  · obtain ⟨t,h,rfl⟩ := cut
    exact pay rem h
  · exact rem x live (fun e => e.elim off cut)

theorem remaining_iff : K2Mer285.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer285.convergence_iff_remaining.trans remaining_iff
end K2Mer291
