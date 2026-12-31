import NexoBridge78
import NexoFold75
namespace NexoFold79
open NexoBridge78 NexoRest51 K2Origin112
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def chosen : List Nat := [65, 107, 214, 401, 644, 816, 821]
def rows : List Nat := [824]
theorem inventory : rows.length=1 ∧ chosen.length=7 ∧ (rows++chosen).Nodup ∧
   NexoFold75.rows.all (fun n => decide (n∈rows ∨ n∈chosen)) = true := by decide +kernel
def Pays (l : List Nat) := ∀ n ∈ l, Paid n
theorem cons (n : Nat) {l : List Nat} (h : Paid n) (t : Pays l) : Pays (n::l) := by
  intro m hm
  rcases List.mem_cons.mp hm with e|e
  · exact e.symm ▸ h
  · exact t m e
theorem payAll : Pays chosen := by
  unfold chosen
  refine cons 65 paid65 ?_
  refine cons 107 paid107 ?_
  refine cons 214 paid214 ?_
  refine cons 401 paid401 ?_
  refine cons 644 paid644 ?_
  refine cons 816 paid816 ?_
  refine cons 821 paid821 ?_
  intro n hn
  simp at hn
def Other1 (z : Nat) := Transfer (NexoCorridor50.J z) ∧ ∀ n ∈ rows, Transfer (NexoMatch42.label NexoBase43.v n z)
theorem step (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i) (pay : Other1 z) : Transfer i := by
  apply NexoFold75.step rem i z r ih
  refine ⟨pay.1,?_⟩
  intro n hn
  have hh := List.all_eq_true.mp inventory.2.2.2 n hn
  simp only [decide_eq_true_eq] at hh
  exact hh.elim (pay.2 n) (fun u => payAll n u i z rem r ih)
def External := ∀ i z, LiveNow i → Root i z → Other1 z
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
end NexoFold79
