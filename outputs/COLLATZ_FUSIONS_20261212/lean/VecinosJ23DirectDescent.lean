import VecinosRank

namespace VecinosJ23DirectDescent

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock

def index (h : Nat) : Nat := VecinosRank.index 9 (7+262144*h)
def terminal (h : Nat) : Nat := 837965+31381059609*h

theorem originalLabel (h : Nat) : Y (index h)=1585446878+2^41*(27*h) := by
  unfold Y index VecinosRank.index
  simp only [Nat.reducePow]
  omega

set_option maxRecDepth 14000 in
/-- The 11 steps to the second auxiliary label followed by its 30-step tail. -/
theorem originalBook (h : Nat) :
    orbit (Y (index h)) 41=terminal h ∧
    oddCount (Y (index h)) 41=19 ∧
    additive (Y (index h)) 41=708063781654 := by
  have base : orbit 1585446878 41=837965 ∧ oddCount 1585446878 41=19 ∧
      additive 1585446878 41=708063781654 := by decide
  obtain ⟨step,count,cost⟩ := cylinder 1585446878 41 (27*h)
  rw [base.1,base.2.1,show (3:Nat)^19=1162261467 by decide] at step
  refine ⟨?_,?_,?_⟩
  · rw [originalLabel,step,terminal,←Nat.mul_assoc]
  · rw [originalLabel,count,base.2.1]
  · rw [originalLabel,cost,base.2.2]

theorem terminalPrice (h : Nat) :
    0<terminal h ∧ terminal h<Y (index h) ∧ terminal h%27=20 := by
  rw [originalLabel]
  unfold terminal
  simp only [Nat.reducePow]
  omega

theorem transferOfSmallerLabels (h : Nat)
    (smaller : ∀ n : Nat, 0<n → n<Y (index h) → n%27=20 → Converges n) :
    Transfer (index h) := by
  intro _
  obtain ⟨positive,lower,label⟩ := terminalPrice h
  apply (converges_shift (Y (index h)) 41).mp
  rw [(originalBook h).1]
  exact smaller _ positive lower label

end VecinosJ23DirectDescent
