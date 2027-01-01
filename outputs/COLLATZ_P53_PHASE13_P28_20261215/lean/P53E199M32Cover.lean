import P53E199M32Rows0
import P53E199M32Rows1

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

theorem m32Cover (i : Nat) (phase : i%32=3) (tern : i%3≠2) :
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

theorem m32Transfer (ext : Exterior) (i : Nat) (phase : i%32=3)
    (tern : i%3≠2) : Transfer i := by
  rcases m32Cover i phase tern with h|h|h|h|h|h|h|h|h|h
  · have eq : i = 3+192*(i/192) := by omega
    rw [eq]
    exact m32Row3 ext (i/192)
  · have eq : i = 67+576*(i/576) := by omega
    rw [eq]
    exact m32Row67 ext (i/576)
  · have eq : i = 259+576*(i/576) := by omega
    rw [eq]
    exact m32Row259 ext (i/576)
  · have eq : i = 451+576*(i/576) := by omega
    rw [eq]
    exact m32Row451 ext (i/576)
  · have eq : i = 99+576*(i/576) := by omega
    rw [eq]
    exact m32Row99 ext (i/576)
  · have eq : i = 163+576*(i/576) := by omega
    rw [eq]
    exact m32Row163 ext (i/576)
  · have eq : i = 291+576*(i/576) := by omega
    rw [eq]
    exact m32Row291 ext (i/576)
  · have eq : i = 355+576*(i/576) := by omega
    rw [eq]
    exact m32Row355 ext (i/576)
  · have eq : i = 483+576*(i/576) := by omega
    rw [eq]
    exact m32Row483 ext (i/576)
  · have eq : i = 547+576*(i/576) := by omega
    rw [eq]
    exact m32Row547 ext (i/576)

end P53E199
