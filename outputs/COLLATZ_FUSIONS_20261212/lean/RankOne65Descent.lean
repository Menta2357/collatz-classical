import VecinosResiduals

namespace RankOne65Descent

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock

def index (s : Nat) : Nat := 308+324*(1+64*s)
def terminal (s : Nat) : Nat := 16220+531441*s

theorem inLowResidual (s : Nat) :
    VecinosResiduals.LowRank (index s) ∧ VecinosResiduals.Eligible65 (index s) :=
  VecinosResiduals.rankOne65Eligible (1+64*s)

/-- EEOOOOEO from the original label, with the same exact book on the progression. -/
theorem historicalBook (s : Nat) :
    orbit (Y (index s)) 8=terminal s ∧
    oddCount (Y (index s)) 8=5 ∧ additive (Y (index s)) 8=908 := by
  have entry : Y (index s)=17084+2^8*(2187*s) := by
    unfold Y index
    simp only [Nat.reducePow]
    omega
  obtain ⟨step,count,cost⟩ := cylinder 17084 8 (2187*s)
  have base : orbit 17084 8=16220 ∧ oddCount 17084 8=5 ∧ additive 17084 8=908 := by decide
  rw [base.1,base.2.1,show (3:Nat)^5=243 by decide] at step
  refine ⟨?_,?_,?_⟩
  · rw [entry,step,terminal,←Nat.mul_assoc]
  · rw [entry,count,base.2.1]
  · rw [entry,cost,base.2.2]

theorem terminalPrice (s : Nat) :
    0<terminal s ∧ terminal s<Y (index s) ∧ terminal s%27=20 := by
  unfold terminal Y index
  omega

theorem transferOfSmallerLabels (s : Nat)
    (smaller : ∀ n : Nat, 0<n → n<Y (index s) → n%27=20 → Converges n) :
    Transfer (index s) := by
  intro _
  obtain ⟨positive,lower,label⟩ := terminalPrice s
  apply (converges_shift (Y (index s)) 8).mp
  rw [(historicalBook s).1]
  exact smaller _ positive lower label

end RankOne65Descent
