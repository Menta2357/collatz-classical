import P53ThreeARight

namespace P53Three

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals

set_option maxHeartbeats 3000000

theorem transferA (i : Nat) (ha : A i) (need : P53Weighted.Need i)
    (ih : IH i) : Transfer i := by
  have split : i%4096=683 ∨ i%4096=2731 := by
    unfold A at ha
    omega
  rcases split with h | h
  · have eq : i=y (i/4096) := by unfold y; omega
    rw [eq] at need ih ⊢
    exact transferRight (i/4096) need ih
  · have eq : i=x (i/4096) := by unfold x; omega
    rw [eq] at ih ⊢
    exact transferLeft (i/4096) ih

end P53Three
