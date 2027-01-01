import NexoCorridor50
import K2Cone10
namespace NexoRest51
open CentralBridge CollatzCharacterBridge.CoberturaInverted K2Origin112
open P53Balance (newRank)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
def Corridor (i : Nat) := ∃ z, Root i z
def Outside := Rest (fun j => K2Golden149.Updated j ∨ Corridor j)
def leftRows := K2Pending112.T.filter fun n => decide (n ∉ K2Cone10.rows)
theorem count : leftRows.length=244 ∧ leftRows.Nodup := by decide +kernel
def Other (z : Nat) := Transfer (NexoCorridor50.J z) ∧
  ∀ n ∈ leftRows, Transfer (NexoMatch42.label NexoBase43.v n z)
private theorem modphase (i m : Nat) (h : 9*i+7=2^m) (le : 11≤m) : i%2048=1137 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,Nat.pow_add,show (2:Nat)^11=2048 from rfl] at h
  omega
theorem phase (i : Nat) (c : Corridor i) : i%2048=1137 := by
  obtain ⟨z,h⟩ := c
  exact modphase i (K2Period.m0+K2Period.L*z) h
    (Nat.le_trans (by decide +kernel : 11 ≤ K2Period.m0) (Nat.le_add_right _ _))
theorem extra (rem : Outside) : K2Gate.Extra Corridor := by
  intro j lj off
  by_cases a : K2Golden149.Added j
  · exact K2Golden149.pay j a
  · exact rem j lj (fun u => u.elim (fun q => q.elim (fun p => off (.inl p)) a) (fun c => off (.inr c)))
theorem step (rem : Outside) (i z : Nat) (h : Root i z) (ih : Below Corridor i)
    (pay : Other z) : Transfer i := by
  apply NexoCorridor50.assemble i z h (local112 phase (extra rem) h ih) _ pay.1
  intro n hn
  by_cases e : n ∈ K2Cone10.rows
  · exact K2Cone10.transfer Corridor phase rem i z h ih n e
  · exact pay.2 n (List.mem_filter.mpr ⟨hn,decide_eq_true e⟩)
def External := ∀ i z, LiveNow i → Root i z → Other z
theorem restore (pay : External) (rem : Outside) : K2Golden149.Remaining := by
  have aux : ∀ b i, LiveNow i → Corridor i → newRank i < b → Transfer i := by
    intro b
    induction b with
    | zero => intro i _ _ hi; exact (Nat.not_lt_zero _ hi).elim
    | succ b ih =>
      intro i li ci hi
      obtain ⟨z,h⟩ := ci
      apply step rem i z h _ (pay i z li h)
      intro j lj cj lt
      exact ih j lj cj (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
  intro i li old
  by_cases ci : Corridor i
  · exact aux (newRank i+1) i li ci (Nat.lt_succ_self _)
  · exact rem i li (fun bad => bad.elim old ci)
theorem remaining_iff (pay : External) : K2Golden149.Remaining ↔ Outside :=
  ⟨fun old i li off => old i li (fun u => off (.inl u)),restore pay⟩
end NexoRest51
