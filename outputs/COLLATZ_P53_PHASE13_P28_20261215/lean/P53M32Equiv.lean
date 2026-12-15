import P53M32Routes0
import P53M32Routes1
import P53M32Routes2
import P53M32Routes3
import P53M32Routes4

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- 3, 195 and 387 modulo 576 form the first progression, 3 mod 192. -/
private theorem cover (i : Nat) (phase : i%32=3) (tern : i%3≠2) :
    i%192=3 ∨ i%576=67 ∨ i%576=259 ∨ i%576=451 ∨ i%576=99 ∨
    i%576=163 ∨ i%576=291 ∨ i%576=355 ∨ i%576=483 ∨ i%576=547 := by
  have residues : ∀ x : Fin 576, x.val%32=3 → x.val%3≠2 →
      x.val%192=3 ∨ x.val=67 ∨ x.val=259 ∨ x.val=451 ∨ x.val=99 ∨
      x.val=163 ∨ x.val=291 ∨ x.val=355 ∨ x.val=483 ∨ x.val=547 := by
    decide +kernel
  have h := residues ⟨i%576, Nat.mod_lt _ (by decide)⟩
  change (i%576)%32=3 → (i%576)%3≠2 →
    (i%576)%192=3 ∨ i%576=67 ∨ i%576=259 ∨ i%576=451 ∨ i%576=99 ∨
    i%576=163 ∨ i%576=291 ∨ i%576=355 ∨ i%576=483 ∨ i%576=547 at h
  rw [Nat.mod_mod_of_dvd i (show 32 ∣ 576 by decide),
      Nat.mod_mod_of_dvd i (show 3 ∣ 576 by decide),
      Nat.mod_mod_of_dvd i (show 192 ∣ 576 by decide)] at h
  exact h phase tern

/-- Every admissible member of the family is paid using the restricted leaves. -/
theorem transferFamily (leaves : Leaves) (i : Nat) (phase : i%32=3)
    (tern : i%3≠2) : Transfer i := by
  rcases cover i phase tern with h|h|h|h|h|h|h|h|h|h
  · have eq : i = 3+192*(i/192) := by omega
    rw [eq]
    exact row3 leaves (i/192)
  · have eq : i = 67+576*(i/576) := by omega
    rw [eq]
    exact row67 leaves (i/576)
  · have eq : i = 259+576*(i/576) := by omega
    rw [eq]
    exact row259 leaves (i/576)
  · have eq : i = 451+576*(i/576) := by omega
    rw [eq]
    exact row451 leaves (i/576)
  · have eq : i = 99+576*(i/576) := by omega
    rw [eq]
    exact row99 leaves (i/576)
  · have eq : i = 163+576*(i/576) := by omega
    rw [eq]
    exact row163 leaves (i/576)
  · have eq : i = 291+576*(i/576) := by omega
    rw [eq]
    exact row291 leaves (i/576)
  · have eq : i = 355+576*(i/576) := by omega
    rw [eq]
    exact row355 leaves (i/576)
  · have eq : i = 483+576*(i/576) := by omega
    rw [eq]
    exact row483 leaves (i/576)
  · have eq : i = 547+576*(i/576) := by omega
    rw [eq]
    exact row547 leaves (i/576)

/-- This direction assumes only the smaller exterior. -/
theorem restore (ext : Outside) : P53Three.Remaining0 := by
  intro i hu
  by_cases phase : i%32=3
  · exact transferFamily (restrict ext) i phase (ternary hu)
  · exact ext i ⟨hu,phase⟩

theorem remaining_iff : P53Three.Remaining0 ↔ Outside := by
  exact ⟨fun old i hv => old i hv.1, restore⟩

/-- The same equivalence if any of the spared sectors are excluded
    from BOTH sides. This does not discharge those sectors. -/
theorem filtered_iff (keep : Nat → Prop)
    (allows : ∀ i, V i → Spare i → keep i) :
    (∀ i, U i → keep i → Transfer i) ↔ (∀ i, V i → keep i → Transfer i) := by
  constructor
  · exact fun old i hv hk => old i hv.1 hk
  · intro ext i hu hk
    by_cases phase : i%32=3
    · have leaves : Leaves := fun j hv sp => ext j hv (allows j hv sp)
      exact transferFamily leaves i phase (ternary hu)
    · exact ext i ⟨hu,phase⟩ hk

theorem spare_iff : (∀ i, U i → Spare i → Transfer i) ↔ Leaves :=
  filtered_iff Spare (fun _ _ h => h)

end P53M32
