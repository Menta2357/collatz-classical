import Mer302

namespace K2Mer304
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer302 (i j b)
open P53Balance (weights522 NewDown)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500

abbrev Prior := K2Mer300.Updated
def Added (x : Nat) : Prop := ∃ n : Nat, x = i n
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem form (n : Nat) : i n = Mer273.I (Mer273.high (392651391+2^29*n)) := rfl
theorem distinct : Function.Injective i := Mer302.origins
theorem phase {x : Nat} (h : Added x) : x%81=15 := by
  obtain ⟨n,rfl⟩ := h
  exact (Mer302.residues n).1

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem unchanged {x : Nat} (ne : x%81≠15) : Updated x ↔ Prior x :=
  ⟨fun u => u.resolve_right (fun h => ne (phase h)), Or.inl⟩

theorem retained (k : Nat) : LiveNow (Mer273.J k) ∧ ¬Updated (Mer273.J k) := by
  have h := K2Mer300.retained k
  refine ⟨h.1,fun u => h.2 ((unchanged (x := Mer273.J k) ?_).mp u)⟩
  rw [show Mer273.J k%81=42 from (Power263.indexAP k).2.1]
  decide

theorem auxExcluded (s : Nat) : ¬Added (Mer273.a s) := by
  rintro ⟨n,e⟩
  exact Mer272R.aCross s (Mer273.high (Mer302.t n)) e

theorem auxRetained (s : Nat) :
    LiveNow (Mer273.a (Mer272R.keep s)) ∧ ¬Updated (Mer273.a (Mer272R.keep s)) := by
  have h := K2Mer300.auxRetained s
  exact ⟨h.1,fun u => u.elim h.2 (auxExcluded _)⟩

theorem auxAlternative (n : Nat) :
    LiveNow (b n) ∧ ((Mer297.Meet (b n) ∧ Transfer (b n)) ∨ ¬Updated (b n)) := by
  have ne : b n%81≠15 := by rw [(Mer302.residues n).2.2]; decide
  rw [unchanged ne]
  exact ⟨(Mer302.ready n).2.2.1,(Mer302.ready n).2.2.2.1⟩

theorem price (n : Nat) : NewDown (i n) (b n) ∧ NewDown (i n) (j n) :=
  Mer302.prices n
theorem weights (n : Nat) : AutoRank.wt weights522 (i n)=1 ∧
    AutoRank.wt weights522 (j n)=1 ∧ AutoRank.wt weights522 (b n)=1 :=
  Mer302.weights n

theorem fresh (n : Nat) : LiveNow (i n) ∧ ¬Prior (i n) := (Mer302.ready n).1
theorem exact_delta (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ ∃ n : Nat, x = i n := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · rintro ⟨n,rfl⟩
    exact ⟨(fresh n).1,(fresh n).2,.inr ⟨n,rfl⟩⟩

theorem gain (n : Nat) : LiveNow (i n) ∧ ¬Prior (i n) ∧ Updated (i n) :=
  (exact_delta _).mpr ⟨n,rfl⟩
theorem witness : LiveNow (i 0) ∧ ¬Prior (i 0) ∧ Updated (i 0) := gain 0

theorem pay (rem : Remaining) (n : Nat) : Transfer (i n) := by
  apply Mer302.payDown n
  intro x live off ne _down
  exact rem x live (fun u => off ((unchanged ne).mp u))

theorem restore (rem : Remaining) : K2Mer300.Remaining := by
  intro x live off
  by_cases cut : Added x
  · obtain ⟨n,rfl⟩ := cut
    exact pay rem n
  · exact rem x live (fun e => e.elim off cut)

theorem remaining_iff : K2Mer300.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer300.convergence_iff_remaining.trans remaining_iff
end K2Mer304
