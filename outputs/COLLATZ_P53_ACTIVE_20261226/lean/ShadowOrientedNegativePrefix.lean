import ShadowOrientedNegativePowerPair
namespace ShadowOrientedNegativePrefix
open CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

/-- Absolute value of the shortcut map on the negative integers. -/
def minusStep (n : Nat) : Nat := if n%2=1 then (3*n-1)/2 else n/2

def minusOrbit (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => minusStep (minusOrbit n k)

def minusOdd (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => minusOdd n k + if minusOrbit n k%2=1 then 1 else 0

theorem pairStep {x y w : Nat} (sum : x+y=2*w) :
    shortcut x+minusStep y=(if y%2=1 then 3 else 1)*w := by
  by_cases odd : y%2=1
  · have ox : x%2=1 := by omega
    simp only [shortcut,minusStep,ox,odd,if_pos]
    omega
  · have ex : x%2≠1 := by omega
    simp only [shortcut,minusStep,if_neg odd,if_neg ex,Nat.one_mul]
    omega

/-- Exact signed-cylinder book without using any negative natural values.
Positive and reflected negative orbits preserve the common parity for k≤h. -/
theorem sumPrefix {n x h c k : Nat} (sum : n+x=2^h*c) (hk : k≤h) :
    orbit n k+minusOrbit x k=2^(h-k)*(3^minusOdd x k*c) := by
  induction k with
  | zero => simpa [orbit,minusOrbit,minusOdd] using sum
  | succ k ih =>
    have H := ih (by omega)
    have E : h-k=(h-(k+1))+1 := by omega
    rw [E,Nat.pow_succ] at H
    rw [show (2^(h-(k+1))*2)*(3^minusOdd x k*c)=2*(2^(h-(k+1))*(3^minusOdd x k*c)) by ac_rfl] at H
    have T := pairStep H
    rw [orbit_succ]
    change shortcut (orbit n k)+minusStep (minusOrbit x k)=
      2^(h-(k+1))*(3^(minusOdd x k+(if minusOrbit x k%2=1 then 1 else 0))*c)
    rw [T]
    by_cases odd : minusOrbit x k%2=1
    · simp only [odd,if_pos,Nat.pow_succ]
      ac_rfl
    · simp [odd]

theorem normalize {n x h c k : Nat} (sum : n+x=2^h*c) (hk : k≤h)
    (seed : minusOrbit x k=1) :
    Converges n ↔ Converges (2^(h-k)*(3^minusOdd x k*c)-1) := by
  have E := sumPrefix sum hk
  rw [seed] at E
  have T : orbit n k=2^(h-k)*(3^minusOdd x k*c)-1 := by omega
  rw [←T]
  exact (converges_shift n k).symm

end ShadowOrientedNegativePrefix
