import Mer283
import Residual63

namespace K2Mer285
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer273 (I J high a)
open Mer273.Rest (win)
open Mer272R (A B keep direct Domain)
open P53Balance (weights522 NewDown)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

abbrev Prior := K2Mer276.Updated
def Wins (x : Nat) : Prop := ∃ r s : Nat, r < 64 ∧ r ≠ 31 ∧ x = I (high (win r s))
def Added (x : Nat) : Prop := Mer283.Added x ∨ Wins x
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem image {x : Nat} (h : Added x) : ∃ t, x = I (high t) := by
  rcases h with ⟨t,_,e⟩ | ⟨r,s,_,_,e⟩
  · exact ⟨t,e⟩
  · exact ⟨win r s,e⟩

theorem fresh {x : Nat} (h : Added x) : LiveNow x ∧ ¬Prior x := by
  rcases h with ⟨t,d,rfl⟩ | ⟨r,s,hr,ne,rfl⟩
  · exact Mer283.fresh d
  · exact (Mer273.Rest.success hr ne s).2.2.2.1.1

theorem retained (k : Nat) : LiveNow (J k) ∧ ¬Updated (J k) := by
  refine ⟨(K2Mer276.retained k).1, ?_⟩
  rintro (p | h)
  · exact (K2Mer276.retained k).2 p
  · obtain ⟨t,e⟩ := image h
    exact K2Mer276.cross k (high t) e

theorem auxRetained (s : Nat) : LiveNow (a (keep s)) ∧ ¬Updated (a (keep s)) := by
  refine ⟨(Mer283.retainedAUX s).1, ?_⟩
  rintro (p | h)
  · exact (Mer283.retainedAUX s).2 (.inl p)
  · obtain ⟨t,e⟩ := image h
    exact Mer272R.aCross (keep s) (high t) e

theorem price {x : Nat} (h : Added x) :
    ∃ k, x = I k ∧ NewDown x (J k) ∧ AutoRank.wt weights522 x = 1 ∧
      AutoRank.wt weights522 (J k) = 1 ∧ LiveNow (J k) ∧ ¬Updated (J k) := by
  obtain ⟨t,rfl⟩ := image h
  exact ⟨high t,rfl,K2Mer276.down _,(K2Mer276.weights _).1,(K2Mer276.weights _).2,retained _⟩

theorem auxPrice (s : Nat) : NewDown (A (keep s)) (a (keep s)) ∧
    AutoRank.wt weights522 (a (keep s)) = 1 := by
  have d : Domain (keep s) := .inl ⟨s,rfl⟩
  exact ⟨Mer272R.downAUX d,(Mer273.aAdmitted _ (Mer272R.phase d)).2⟩

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem exact_delta (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Mer283.Added x ∨ Wins x := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · exact fun h => ⟨(fresh h).1,(fresh h).2,.inr h⟩

theorem gainKeep (s : Nat) : Added (A (keep s)) := .inl ⟨_,.inl ⟨s,rfl⟩,rfl⟩
theorem gainDirect (s : Nat) : Added (A (direct s)) := .inl ⟨_,.inr ⟨s,rfl⟩,rfl⟩
theorem gainWin {r : Nat} (hr : r < 64) (ne : r ≠ 31) (s : Nat) :
    win r s % 64 = r ∧ Added (I (high (win r s))) :=
  ⟨(Mer273.Rest.success hr ne s).1,.inr ⟨r,s,hr,ne,rfl⟩⟩

theorem source (rem : Remaining) (k : Nat) : Transfer (J k) :=
  rem _ (retained k).1 (retained k).2
theorem payKeep (rem : Remaining) (s : Nat) : Transfer (A (keep s)) :=
  Mer272R.routeKeep s (rem _ (auxRetained s).1 (auxRetained s).2) (source rem (high (keep s)))
theorem payDirect (rem : Remaining) (s : Nat) : Transfer (A (direct s)) :=
  Mer272R.routeDirect s (source rem (high (direct s)))
theorem payWin (rem : Remaining) {r : Nat} (hr : r < 64) (ne : r ≠ 31) (s : Nat) :
    Transfer (I (high (win r s))) :=
  (Mer273.Rest.success hr ne s).2.2.2.2.2 (source rem (high (win r s)))
theorem pay (rem : Remaining) {x : Nat} (h : Added x) : Transfer x := by
  rcases h with ⟨t,d,rfl⟩ | ⟨r,s,hr,ne,rfl⟩
  · rcases d with ⟨s,rfl⟩ | ⟨s,rfl⟩
    · exact payKeep rem s
    · exact payDirect rem s
  · exact payWin rem hr ne s

theorem restore (rem : Remaining) : K2Mer276.Remaining := by
  intro x live off
  by_cases h : Added x
  · exact pay rem h
  · exact rem x live (fun e => e.elim off h)
theorem remaining_iff : K2Mer276.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer276.convergence_iff_remaining.trans remaining_iff
end K2Mer285
