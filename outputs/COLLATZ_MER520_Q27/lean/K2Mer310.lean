import Mer307

namespace K2Mer310
open CentralBridge (LiveNow Rest)
open CollatzCharacterBridge.CoberturaInverted (Transfer Converges)
open Mer307 (Row i j b)
open P53Balance (weights522 NewDown)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1500

abbrev Prior := K2Mer304.Updated
def Added (x : Nat) : Prop := ∃ (p : Row) (n : Nat), x = i p n
def Updated (x : Nat) : Prop := Prior x ∨ Added x
def Remaining : Prop := Rest Updated

theorem form (p : Row) (n : Nat) :
    i p n = Mer273.I (Mer273.high (Mer307.t0 p + 2^(Mer307.D p+11)*n)) := rfl
theorem five (x : Nat) : Added x ↔
    (∃ n, x = i .k7 n) ∨ (∃ n, x = i .k8 n) ∨ (∃ n, x = i .k9 n) ∨
    (∃ n, x = i .k10 n) ∨ (∃ n, x = i .k11 n) := by
  constructor
  · rintro ⟨p,n,rfl⟩
    cases p
    · exact .inl ⟨n,rfl⟩
    · exact .inr (.inl ⟨n,rfl⟩)
    · exact .inr (.inr (.inl ⟨n,rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨n,rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨n,rfl⟩)))
  · rintro (⟨n,e⟩ | ⟨n,e⟩ | ⟨n,e⟩ | ⟨n,e⟩ | ⟨n,e⟩)
    · exact ⟨.k7,n,e⟩
    · exact ⟨.k8,n,e⟩
    · exact ⟨.k9,n,e⟩
    · exact ⟨.k10,n,e⟩
    · exact ⟨.k11,n,e⟩

theorem distinct {p q : Row} {n m : Nat} (e : i p n = i q m) :
    p=q ∧ n=m := Mer307.disjoint e
theorem phase {x : Nat} (h : Added x) : x%81=15 := by
  obtain ⟨p,n,rfl⟩ := h
  exact (Mer307.residues p n).1

theorem preserve_all_cuts (x : Nat) : Prior x → Updated x := Or.inl
theorem unchanged {x : Nat} (ne : x%81≠15) : Updated x ↔ Prior x :=
  ⟨fun u => u.resolve_right (fun h => ne (phase h)), Or.inl⟩

theorem retained (k : Nat) : LiveNow (Mer273.J k) ∧ ¬Updated (Mer273.J k) := by
  have h := K2Mer304.retained k
  refine ⟨h.1,fun u => h.2 ((unchanged (x := Mer273.J k) ?_).mp u)⟩
  rw [show Mer273.J k%81=42 from (Power263.indexAP k).2.1]
  decide

theorem auxExcluded (s : Nat) : ¬Added (Mer273.a s) := by
  rintro ⟨p,n,e⟩
  exact Mer272R.aCross s (Mer273.high (Mer307.t p n)) e

theorem auxRetained (s : Nat) :
    LiveNow (Mer273.a (Mer272R.keep s)) ∧ ¬Updated (Mer273.a (Mer272R.keep s)) := by
  have h := K2Mer304.auxRetained s
  exact ⟨h.1,fun u => u.elim h.2 (auxExcluded _)⟩

theorem previousB (n : Nat) : Updated (Mer302.b n) ↔ Prior (Mer302.b n) :=
  unchanged (by rw [(Mer302.residues n).2.2]; decide)

theorem auxAlternative (p : Row) (n : Nat) :
    LiveNow (b p n) ∧ ((Mer297.Meet (b p n) ∧ Transfer (b p n)) ∨ ¬Updated (b p n)) := by
  have ne : b p n%81≠15 := by rw [(Mer307.residues p n).2.2]; decide
  rw [unchanged ne]
  exact ⟨(Mer307.ready p n).2.2.1,(Mer307.ready p n).2.2.2.1⟩

theorem price (p : Row) (n : Nat) : NewDown (i p n) (b p n) ∧ NewDown (i p n) (j p n) :=
  Mer307.prices p n
theorem weights (p : Row) (n : Nat) : AutoRank.wt weights522 (i p n)=1 ∧
    AutoRank.wt weights522 (j p n)=1 ∧ AutoRank.wt weights522 (b p n)=1 :=
  Mer307.weights p n

theorem fresh (p : Row) (n : Nat) : LiveNow (i p n) ∧ ¬Prior (i p n) :=
  (Mer307.ready p n).1
theorem exact_delta (x : Nat) :
    (LiveNow x ∧ ¬Prior x ∧ Updated x) ↔ ∃ (p : Row) (n : Nat), x = i p n := by
  constructor
  · exact fun ⟨_,off,u⟩ => Or.resolve_left u off
  · rintro ⟨p,n,rfl⟩
    exact ⟨(fresh p n).1,(fresh p n).2,.inr ⟨p,n,rfl⟩⟩

theorem gain (p : Row) (n : Nat) : LiveNow (i p n) ∧ ¬Prior (i p n) ∧ Updated (i p n) :=
  (exact_delta _).mpr ⟨p,n,rfl⟩
theorem witness (p : Row) : LiveNow (i p 0) ∧ ¬Prior (i p 0) ∧ Updated (i p 0) := gain p 0

theorem pay (rem : Remaining) (p : Row) (n : Nat) : Transfer (i p n) := by
  apply Mer307.payDown p n
  intro x live off ne _down
  exact rem x live (fun u => off ((unchanged ne).mp u))

theorem restore (rem : Remaining) : K2Mer304.Remaining := by
  intro x live off
  by_cases cut : Added x
  · obtain ⟨p,n,rfl⟩ := cut
    exact pay rem p n
  · exact rem x live (fun e => e.elim off cut)

theorem remaining_iff : K2Mer304.Remaining ↔ Remaining :=
  ⟨fun rem x live off => rem x live (fun p => off (.inl p)), restore⟩
theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  K2Mer304.convergence_iff_remaining.trans remaining_iff
end K2Mer310
