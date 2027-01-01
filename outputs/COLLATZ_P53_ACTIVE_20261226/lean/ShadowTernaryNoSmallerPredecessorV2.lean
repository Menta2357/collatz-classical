import ShadowOrientedRegionGeneratedPairsRows
namespace ShadowTernaryNoSmallerPredecessorV2
open TerrasClock

/-- All arrivals to residue zero modulo 3 are pure powers-of-two descent.
This statement has no time bound, price bound, or convergence premise. -/
theorem onlyEven (n k : Nat) (h : orbit n k % 3=0) :
    n=2^k*orbit n k := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have H : shortcut (orbit n k)%3=0 := by simpa [orbit] using h
    by_cases E : orbit n k%2=0
    · have P := shortcut_even E
      have Q : orbit n k%3=0 := by omega
      calc
        n=2^k*orbit n k := ih Q
        _=2^(k+1)*orbit n (k+1) := by
          rw [orbit,Nat.pow_succ,Nat.mul_assoc,P]
    · have P := shortcut_odd (show orbit n k%2=1 by omega)
      omega

theorem noSmaller (n k p : Nat) (arrival : orbit n k=p) (div3 : p%3=0) :
    p≤n := by
  have H := onlyEven n k (by rw [arrival]; exact div3)
  rw [arrival] at H
  have P : 0 < 2^k := Nat.pow_pos (by decide)
  have L := Nat.mul_le_mul_right p (show 1≤2^k by omega)
  omega
end ShadowTernaryNoSmallerPredecessorV2
