import VecinosRank

namespace VecinosJ23FirstAux

open CollatzCharacterBridge.CoberturaInverted
open TerrasClock

def cofactor (h : Nat) : Nat := 7+8388608*h
def original (h : Nat) : Nat := VecinosRank.index 9 (cofactor h)
def auxiliary (h : Nat) : Nat := VecinosRank.firstAux 9 (cofactor h)
def terminal (h : Nat) : Nat := 1546280543+1853020188851841*h

theorem originalLabel (h : Nat) : Y (original h)=1585446878+1899956092796928*h := by
  unfold Y original VecinosRank.index cofactor
  simp only [Nat.reducePow]
  omega

theorem auxiliaryBook (h : Nat) :
    orbit (Y (auxiliary h)) 38=terminal h ∧
    oddCount (Y (auxiliary h)) 38=19 ∧
    additive (Y (auxiliary h)) 38=535033037690 := by
  have entry : Y (auxiliary h)=365699432306+2^38*(1594323*h) := by
    unfold Y auxiliary VecinosRank.firstAux cofactor
    simp only [Nat.reducePow]
    omega
  have base : orbit 365699432306 38=1546280543 ∧
      oddCount 365699432306 38=19 ∧ additive 365699432306 38=535033037690 := by
    decide
  obtain ⟨step,count,cost⟩ := cylinder 365699432306 38 (1594323*h)
  rw [base.1,base.2.1,show (3:Nat)^19=1162261467 by decide] at step
  refine ⟨?_,?_,?_⟩
  · rw [entry,step,terminal,←Nat.mul_assoc]
  · rw [entry,count,base.2.1]
  · rw [entry,cost,base.2.2]

theorem priceAtOriginal (h : Nat) :
    0<terminal h ∧ terminal h<Y (original h) ∧ terminal h%27=20 := by
  rw [originalLabel]
  unfold terminal
  omega

theorem firstAuxTransfer (h : Nat)
    (smaller : ∀ n : Nat, 0<n → n<Y (original h) → n%27=20 → Converges n) :
    Transfer (auxiliary h) := by
  intro _
  obtain ⟨positive,lower,label⟩ := priceAtOriginal h
  apply (converges_shift (Y (auxiliary h)) 38).mp
  rw [(auxiliaryBook h).1]
  exact smaller _ positive lower label

theorem transferOfSecondAux (h : Nat)
    (smaller : ∀ n : Nat, 0<n → n<Y (original h) → n%27=20 → Converges n)
    (second : Transfer (VecinosRank.secondAux 9 (cofactor h))) : Transfer (original h) :=
  VecinosRank.transferOfAuxiliaries 9 (cofactor h) (by unfold cofactor; omega)
    (firstAuxTransfer h smaller) second

end VecinosJ23FirstAux
