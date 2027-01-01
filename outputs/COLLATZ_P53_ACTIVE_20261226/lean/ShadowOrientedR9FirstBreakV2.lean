import ShadowOrientedR9CyclePaymentV2
namespace ShadowOrientedR9FirstBreakV2
open ShadowOrientedNegativePrefix TerrasClock
set_option maxHeartbeats 1500000

theorem minusOrbit_add (n k l : Nat) :
    minusOrbit n (k+l)=minusOrbit (minusOrbit n k) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change minusStep (minusOrbit n (k+l))=minusStep (minusOrbit (minusOrbit n k) l)
    rw [ih]

theorem minusOdd_add (n k l : Nat) :
    minusOdd n (k+l)=minusOdd n k+minusOdd (minusOrbit n k) l := by
  induction l with
  | zero => simp [minusOdd]
  | succ l ih =>
    rw [Nat.add_succ,minusOdd,ih,minusOrbit_add,minusOdd,Nat.add_assoc]

theorem orbitLaps (q : Nat) : minusOrbit 17 (11*q)=17 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ,minusOrbit_add,ih]
    decide +kernel

theorem oddLaps (q : Nat) : minusOdd 17 (11*q)=7*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ,minusOdd_add,orbitLaps,ih,Nat.mul_succ,show minusOdd 17 11=7 by decide +kernel]

theorem orbitPeriod (H : Nat) :
    minusOrbit 17 H=minusOrbit 17 (H%11) := by
  calc
    _ = minusOrbit 17 (11*(H/11)+H%11) := congrArg (minusOrbit 17) (by omega)
    _ = _ := by rw [minusOrbit_add,orbitLaps]

theorem oddPeriod (H : Nat) :
    minusOdd 17 H=7*(H/11)+minusOdd 17 (H%11) := by
  calc
    _=minusOdd 17 (11*(H/11)+H%11) := congrArg (minusOdd 17) (by omega)
    _=_ := by rw [minusOdd_add,orbitLaps,oddLaps]

/-- Every earlier parity is that of the negative cycle. -/
theorem beforeBreak {n H d k : Nat} (sum : n+17=2^H*d) (hk : k<H) :
    orbit n k%2=minusOrbit 17 k%2 := by
  have E := sumPrefix sum (show k≤H by omega)
  have P : 2^(H-k)=2*2^(H-k-1) := by
    calc
      _=2^((H-k-1)+1) := congrArg (fun q : Nat => 2^q) (by omega)
      _= _ := by rw [Nat.pow_succ,Nat.mul_comm]
  rw [P,show (2*2^(H-k-1))*(3^minusOdd 17 k*d)=2*(2^(H-k-1)*(3^minusOdd 17 k*d)) by ac_rfl] at E
  omega

/-- At the exact dyadic exhaustion the parity changes and the arithmetic
book is known for an unbounded number of complete negative cycles. -/
theorem firstBreak {n H d : Nat} (sum : n+17=2^H*d) (odd : d%2=1) :
    orbit n H+minusOrbit 17 (H%11)=3^(7*(H/11)+minusOdd 17 (H%11))*d ∧
    orbit n H%2≠minusOrbit 17 (H%11)%2 := by
  have E := sumPrefix sum (show H≤H by omega)
  simp only [Nat.sub_self,Nat.pow_zero,Nat.one_mul] at E
  rw [orbitPeriod,oddPeriod] at E
  refine ⟨E,?_⟩
  have P : (3^(7*(H/11)+minusOdd 17 (H%11))*d)%2=1 := by
    rw [Nat.mul_mod,odd,Nat.pow_mod]
    simp
  omega

end ShadowOrientedR9FirstBreakV2
