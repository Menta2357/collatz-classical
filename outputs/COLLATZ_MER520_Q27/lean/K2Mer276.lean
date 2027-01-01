import Mer273Masks

namespace K2Mer276
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer273 (I J low high)
open P53Balance (weights522)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

abbrev Prior := K2Mer262.Updated
def G (k : Nat) : Prop :=
  ∃ h t m : Nat, 180 < h ∧ k = Height267.R h t ∧ Height267.Guard h t m
def Eligible (k : Nat) : Prop :=
  G k ∨ (∃ t, k = low t) ∨ ∃ t, t % 64 = 31 ∧ k = high t
def Added (x : Nat) : Prop := ∃ k, Eligible k ∧ x = I k
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem admitted {k : Nat} (e : Eligible k) :
    (LiveNow (I k) ∧ ¬Prior (I k)) ∧ (Transfer (J k) → Transfer (I k)) := by
  rcases e with ⟨h,t,m,hh,rfl,g⟩ | ⟨t,rfl⟩ | ⟨t,p,rfl⟩
  · exact ⟨(Mer271.outside hh t).1, Height267.route g⟩
  · exact ⟨(Mer273.ready398 t).1, Mer273.route398 t⟩
  · exact ⟨(Mer273.ready400 t p).1, Mer273.route400 t p⟩

theorem cross (k l : Nat) : J k ≠ I l := Mer271.cross81 k l
theorem retained (k : Nat) : LiveNow (J k) ∧ ¬Updated (J k) := by
  refine ⟨(Mer273.jRetained k).1, ?_⟩
  rintro (p | ⟨l,_,eq⟩)
  · exact (Mer273.jRetained k).2 p
  · exact cross k l eq

theorem oldRetained (s : Nat) : LiveNow (Power263.J s) ∧ ¬Updated (Power263.J s) :=
  retained (Power263.r s)
theorem down (k : Nat) : P53Balance.NewDown (I k) (J k) := Mer265.down (Power263.ap k)
theorem weights (k : Nat) :
    AutoRank.wt weights522 (I k) = 1 ∧ AutoRank.wt weights522 (J k) = 1 :=
  Mer265.weights (Power263.ap k)
theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem exact_delta (x : Nat) : (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ Added x := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · rintro ⟨k,e,rfl⟩
    exact ⟨(admitted e).1.1,(admitted e).1.2,.inr ⟨k,e,rfl⟩⟩

theorem gain {k : Nat} (e : Eligible k) : LiveNow (I k) ∧ ¬Prior (I k) ∧ Updated (I k) :=
  (exact_delta _).mpr ⟨k,e,rfl⟩
theorem gain398 (t : Nat) : LiveNow (I (low t)) ∧ ¬Prior (I (low t)) ∧ Updated (I (low t)) :=
  gain (.inr (.inl ⟨t,rfl⟩))
theorem gain400 (t : Nat) (p : t % 64 = 31) :
    LiveNow (I (high t)) ∧ ¬Prior (I (high t)) ∧ Updated (I (high t)) :=
  gain (.inr (.inr ⟨t,p,rfl⟩))
theorem everyHeight (h : Nat) (hh : 180 < h) (L : Nat) :
    ∃ x, L < x ∧ Height267.Exact h (9*x+7) ∧ LiveNow x ∧ ¬Prior x ∧ Updated x := by
  obtain ⟨m,t,_,_,lt,g,ex,_⟩ := Height267.allHeights h (Nat.le_of_lt hh) L
  exact ⟨Height267.A h t,lt,ex,gain (k := Height267.R h t) (.inl ⟨h,t,m,hh,rfl,g⟩)⟩

theorem pay (rem : Remaining) {k : Nat} (e : Eligible k) : Transfer (I k) :=
  (admitted e).2 (rem (J k) (retained k).1 (retained k).2)
theorem restore (rem : Remaining) : K2Mer262.Remaining := by
  intro x live off
  by_cases a : Added x
  · obtain ⟨k,e,rfl⟩ := a
    exact pay rem e
  · exact rem x live (fun u => Or.elim u off a)
theorem remaining_iff : K2Mer262.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer262.remaining.trans remaining_iff
end K2Mer276
