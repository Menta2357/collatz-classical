import NexoRegion

namespace CollatzCharacterBridge.NexoSingleSwap5568

open CoberturaV4Kernel (C Y IH Transfer)
open TerrasClock (orbit oddCount additive)

def parameter (h : Nat) : Nat := 5568 + 131072*h

/-- The parameter activates a swap and its dyadic reserve funds exactly one. -/
theorem single_phase (h : Nat) :
    parameter h % 512 = 448 ∧
      512 ∣ 97*parameter h+64 ∧ ¬ 1024 ∣ 97*parameter h+64 := by
  have parity : (97*parameter h+64)%1024=512 := by
    dsimp only [parameter]
    omega
  refine ⟨by unfold parameter; omega, ⟨1055+24832*h, ?_⟩, ?_⟩
  · unfold parameter
    omega
  · rintro ⟨q, hq⟩
    rw [hq] at parity
    omega

/-- The lift of the physical word EEOEEEEEEOEOEEEEE retains the clock,
number of odd steps and additive from the original Y. -/
theorem physical_book (h : Nat) :
    orbit (Y (parameter h)) 17 = 31+729*h ∧
      oddCount (Y (parameter h)) 17 = 3 ∧
      additive (Y (parameter h)) 17 = 3620 := by
  have initial : Y (parameter h) = 150356 + 2^17*(27*h) := by
    change 27*(5568+131072*h)+20 = _
    simp only [Nat.reducePow]
    omega
  rw [initial]
  obtain ⟨landing, count, cost⟩ := CoberturaInverted.cylinder 150356 17 (27*h)
  rw [show orbit 150356 17=31 by decide, show oddCount 150356 17=3 by decide] at landing
  refine ⟨?_, count.trans (by decide), cost.trans (by decide)⟩
  simpa only [Nat.reducePow, ← Nat.mul_assoc, Nat.reduceMul] using landing

theorem convergesRight (h : Nat) (ih : IH (parameter h)) :
    C (Y (parameter h)) := by
  have price : 171*(31+729*h+1) ≤ parameter h := by
    unfold parameter
    omega
  apply (CoberturaInverted.converges_shift (Y (parameter h)) 17).mp
  rw [(physical_book h).1]
  exact NexoRegion.converges_of_le ih _ (by omega) price

theorem transfer (h : Nat) (ih : IH (parameter h)) : Transfer (parameter h) :=
  fun _ => convergesRight h ih

end CollatzCharacterBridge.NexoSingleSwap5568
