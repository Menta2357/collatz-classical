import Lean
namespace MinYGet
def X (a : Nat) := 3*a+2
def Y (a : Nat) := 27*a+20
def Down (w : Nat → Nat) (a j : Nat) : Prop :=
  4096*(w j*(2*j+1))<729*(w a*(2*a+1))
theorem indexDown (w : Nat → Nat) (a j : Nat) (H : Down w a j)
    (Q : 729*w a≤4096*w j) : j<a := by
  by_cases L : j<a
  · exact L
  · have E : 2*a+1≤2*j+1 := by omega
    have B := Nat.mul_le_mul Q E
    unfold Down at H
    simp only [Nat.mul_assoc] at B
    omega
theorem smallWeight (w : Nat → Nat) (a j : Nat) (H : Down w a j)
    (A : w a≤5) (J : 1≤w j) : j<a :=
  indexDown w a j H (by omega)
theorem getOfMinY (C : Nat → Prop) (Live : Nat → Prop) (w : Nat → Nat)
    (a : Nat) (W : w a≤5) (positive : ∀ j,1≤w j)
    (odd : ∀ j,Live j → j%2=1)
    (ih : ∀ j<a,j%2=1 → C (Y j)) :
    ∀ j,Live j → Down w a j → C (X j) → C (Y j) := by
  intro j J D _
  exact ih j (smallWeight w a j D W (positive j)) (odd j J)
theorem getOfRatio (C : Nat → Prop) (Live : Nat → Prop) (w : Nat → Nat)
    (a : Nat) (odd : ∀ j,Live j → j%2=1)
    (ratio : ∀ j,Live j → Down w a j → 729*w a≤4096*w j)
    (ih : ∀ j<a,j%2=1 → C (Y j)) :
    ∀ j,Live j → Down w a j → C (X j) → C (Y j) := by
  intro j J D _
  exact ih j (indexDown w a j D (ratio j J D)) (odd j J)
end MinYGet
