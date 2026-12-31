import NexoBridge74
import NexoFold72
namespace NexoFold75
open NexoBridge74 NexoRest51 K2Origin112
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def chosen : List Nat := [88, 115, 206, 213, 333, 535, 675, 712, 718, 782, 804, 805, 806, 812]
def rows : List Nat := [65, 107, 214, 401, 644, 816, 821, 824]
theorem inventory : rows.length=8 ∧ chosen.length=14 ∧ (rows++chosen).Nodup ∧
   NexoFold72.rows.all (fun n => decide (n∈rows ∨ n∈chosen)) = true := by decide +kernel
def Pays (l : List Nat) := ∀ n ∈ l, Paid n
theorem cons (n : Nat) {l : List Nat} (h : Paid n) (t : Pays l) : Pays (n::l) := by
  intro m hm
  rcases List.mem_cons.mp hm with e|e
  · exact e.symm ▸ h
  · exact t m e
theorem payAll : Pays chosen := by
  unfold chosen
  refine cons 88 paid88 ?_
  refine cons 115 paid115 ?_
  refine cons 206 paid206 ?_
  refine cons 213 paid213 ?_
  refine cons 333 paid333 ?_
  refine cons 535 paid535 ?_
  refine cons 675 paid675 ?_
  refine cons 712 paid712 ?_
  refine cons 718 paid718 ?_
  refine cons 782 paid782 ?_
  refine cons 804 paid804 ?_
  refine cons 805 paid805 ?_
  refine cons 806 paid806 ?_
  refine cons 812 paid812 ?_
  intro n hn
  simp at hn
def Other8 (z : Nat) := Transfer (NexoCorridor50.J z) ∧ ∀ n ∈ rows, Transfer (NexoMatch42.label NexoBase43.v n z)
theorem step (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i) (pay : Other8 z) : Transfer i := by
  apply NexoFold72.step rem i z r ih
  refine ⟨pay.1,?_⟩
  intro n hn
  have hh := List.all_eq_true.mp inventory.2.2.2 n hn
  simp only [decide_eq_true_eq] at hh
  exact hh.elim (pay.2 n) (fun u => payAll n u i z rem r ih)
def External := ∀ i z, LiveNow i → Root i z → Other8 z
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
end NexoFold75
