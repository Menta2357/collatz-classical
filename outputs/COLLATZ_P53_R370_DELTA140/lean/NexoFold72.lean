import NexoBridge71
import NexoFold68
namespace NexoFold72
open NexoBridge71 NexoRest51 K2Origin112
open CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def chosen : List Nat := [16, 47, 70, 121, 122, 129, 131, 141, 151, 158, 172, 174, 193, 200, 221, 223, 235, 291, 316, 330, 382, 417, 419, 423, 426, 444, 446, 465, 470, 487, 524, 529, 552, 554, 558, 559, 579, 580, 582, 587, 604, 620, 625, 654, 658, 673, 683, 694, 704, 735, 743, 758, 766, 775, 780, 781, 785, 786, 800, 807, 813, 818]
def rows : List Nat := [65, 88, 107, 115, 206, 213, 214, 333, 401, 535, 644, 675, 712, 718, 782, 804, 805, 806, 812, 816, 821, 824]
theorem inventory : rows.length=22 ∧ chosen.length=62 ∧ (rows++chosen).Nodup ∧
   K2Assembly320.rows.all (fun n => decide (n∈rows ∨ n∈chosen)) = true := by decide +kernel
def Pays (l : List Nat) := ∀ n ∈ l, Paid n
theorem cons (n : Nat) {l : List Nat} (h : Paid n) (t : Pays l) : Pays (n::l) := by
  intro m hm
  rcases List.mem_cons.mp hm with e|e
  · exact e.symm ▸ h
  · exact t m e
theorem payAll : Pays chosen := by
  unfold chosen
  refine cons 16 paid16 ?_
  refine cons 47 paid47 ?_
  refine cons 70 paid70 ?_
  refine cons 121 paid121 ?_
  refine cons 122 paid122 ?_
  refine cons 129 paid129 ?_
  refine cons 131 paid131 ?_
  refine cons 141 paid141 ?_
  refine cons 151 paid151 ?_
  refine cons 158 paid158 ?_
  refine cons 172 paid172 ?_
  refine cons 174 paid174 ?_
  refine cons 193 paid193 ?_
  refine cons 200 paid200 ?_
  refine cons 221 paid221 ?_
  refine cons 223 paid223 ?_
  refine cons 235 paid235 ?_
  refine cons 291 paid291 ?_
  refine cons 316 paid316 ?_
  refine cons 330 paid330 ?_
  refine cons 382 paid382 ?_
  refine cons 417 paid417 ?_
  refine cons 419 paid419 ?_
  refine cons 423 paid423 ?_
  refine cons 426 paid426 ?_
  refine cons 444 paid444 ?_
  refine cons 446 paid446 ?_
  refine cons 465 paid465 ?_
  refine cons 470 paid470 ?_
  refine cons 487 paid487 ?_
  refine cons 524 paid524 ?_
  refine cons 529 paid529 ?_
  refine cons 552 paid552 ?_
  refine cons 554 paid554 ?_
  refine cons 558 paid558 ?_
  refine cons 559 paid559 ?_
  refine cons 579 paid579 ?_
  refine cons 580 paid580 ?_
  refine cons 582 paid582 ?_
  refine cons 587 paid587 ?_
  refine cons 604 paid604 ?_
  refine cons 620 paid620 ?_
  refine cons 625 paid625 ?_
  refine cons 654 paid654 ?_
  refine cons 658 paid658 ?_
  refine cons 673 paid673 ?_
  refine cons 683 paid683 ?_
  refine cons 694 paid694 ?_
  refine cons 704 paid704 ?_
  refine cons 735 paid735 ?_
  refine cons 743 paid743 ?_
  refine cons 758 paid758 ?_
  refine cons 766 paid766 ?_
  refine cons 775 paid775 ?_
  refine cons 780 paid780 ?_
  refine cons 781 paid781 ?_
  refine cons 785 paid785 ?_
  refine cons 786 paid786 ?_
  refine cons 800 paid800 ?_
  refine cons 807 paid807 ?_
  refine cons 813 paid813 ?_
  refine cons 818 paid818 ?_
  intro n hn
  simp at hn
def Other22 (z : Nat) := Transfer (NexoCorridor50.J z) ∧ ∀ n ∈ rows, Transfer (NexoMatch42.label NexoBase43.v n z)
theorem step (rem : Outside) (i z : Nat) (r : Root i z) (ih : Below Corridor i) (pay : Other22 z) : Transfer i := by
  apply NexoFold68.recover z i r rem ih
  refine ⟨pay.1,?_⟩
  intro n hn
  have hh := List.all_eq_true.mp inventory.2.2.2 n hn
  simp only [decide_eq_true_eq] at hh
  exact hh.elim (pay.2 n) (fun u => payAll n u i z rem r ih)
def External := ∀ i z, LiveNow i → Root i z → Other22 z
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
end NexoFold72
