import CollatzResidualBase0Rank0
import Base0Return45
import Base0Cuts34
import Base0AnchorM2
import Base0Cross163

namespace CollatzResidualBase0Rank0Cylinder45

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Return45 (originalA SmallIH)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Excluded (i : Nat) : Prop :=
  (∃ j, i=originalA (7113+2^48*j)) ∨
  (∃ j, i=originalA (3+2^109*j)) ∨
  (∃ j, i=originalA (4+2^60*j)) ∨
  (∃ j, i=originalA (2^40*(j+1)-2)) ∨
  (∃ j, i=originalA (2^71*(j+1)-163))

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → Transfer i

theorem transferExcluded {i : Nat} (hit : Excluded i) (small : SmallIH i) :
    Transfer i := by
  rcases hit with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Base0Return45.shiftedOriginal j small
  · exact Base0Cuts34.cut3Transfer j small
  · exact Base0Cuts34.cut4Transfer j small
  · have eq : 2^40*(j+1)-2 = Base0AnchorM2.tM2 j := by
      unfold Base0AnchorM2.tM2
      simp only [Nat.reducePow]
      omega
    rw [eq] at small ⊢
    exact Base0AnchorM2.anchorTransfer j small
  · have eq : 2^71*(j+1)-163 = Base0Cross163.t163 j := by
      unfold Base0Cross163.t163
      simp only [Nat.reducePow]
      omega
    rw [eq] at small ⊢
    exact Base0Cross163.crossTransfer j small

theorem restore (rem : Remaining0) (i : Nat) :
    i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i → Transfer i := by
  induction i using Nat.strongRecOn with
  | ind a smaller =>
    intro odd eligible no15 noDirect
    by_cases hit : Excluded a
    · exact transferExcluded hit smaller
    · exact rem a odd eligible no15 noDirect hit

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 := by
  apply CollatzResidualBase0Rank0.convergence_iff_odd.trans
  exact ⟨fun old i odd eligible no15 noDirect _ => old i odd eligible no15 noDirect,
    restore⟩

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → Transfer i) :=
  convergence_iff_remaining

private theorem noPrefix45 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%1024=45) : False := by
  cases pre <;> omega

theorem original_admitted (t : Nat) :
    (originalA t)%2=1 ∧ Eligible0 (originalA t) ∧ (originalA t)%32≠15 ∧
      ¬Base0Direct27.Direct (originalA t) := by
  refine ⟨by unfold originalA; omega, ?_, by unfold originalA; omega, ?_⟩
  · unfold originalA
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m,h⟩
      omega
    · rintro ⟨m,h⟩
      omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,e,eq,book,_⟩)
      · omega
      · have multiple : 81*b+25=32*(4^k*e) := by simpa [Nat.mul_assoc] using book
        omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact noPrefix45 pre (by unfold originalA; omega)

theorem excluded_fresh {i : Nat} (hit : Excluded i) :
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i := by
  rcases hit with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    exact original_admitted _

/-- Distinct residues of the parameter imply disjoint original progressions. -/
theorem parameter_residues (j : Nat) :
    (7113+2^48*j)%8=1 ∧ (3+2^109*j)%8=3 ∧ (4+2^60*j)%8=4 ∧
    (2^40*(j+1)-2)%8=6 ∧ (2^71*(j+1)-163)%8=5 := by
  simp only [Nat.reducePow]
  omega

theorem original_injective {s t : Nat} (eq : originalA s = originalA t) : s=t := by
  unfold originalA at eq
  omega

end CollatzResidualBase0Rank0Cylinder45
