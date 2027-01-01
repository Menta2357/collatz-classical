import Mer489

namespace Mer490
open TerrasClock Mer481

def b (k : Nat) := k/4080710436
def time (k : Nat) := Mer489.time 7 k
def failAt (k x : Nat) := decide (2^(k/4) ≤ orbit x (time k))

theorem clock {k : Nat} (hk : 2000≤k) :
    390*k≤100*time k ∧ 100*time k≤393*k := by
  simp only [time, Mer489.time]
  omega

-- Round each required length up before going back one stage.
theorem budget (k : Nat) : 716800000*b k ≤ Mer489.last 7 k := by
  have a0 : 4080710436*b k ≤ k := by unfold b; omega
  have a1 : 3182954140*b k ≤ 78*(k)/100 := by omega
  have a2 : 2482704229*b k ≤ 78*(78*(k)/100)/100 := by omega
  have a3 : 1936509298*b k ≤ 78*(78*(78*(k)/100)/100)/100 := by omega
  have a4 : 1510477252*b k ≤ 78*(78*(78*(78*(k)/100)/100)/100)/100 := by omega
  have a5 : 1178172256*b k ≤ 78*(78*(78*(78*(78*(k)/100)/100)/100)/100)/100 := by omega
  have a6 : 918974359*b k ≤ 78*(78*(78*(78*(78*(78*(k)/100)/100)/100)/100)/100)/100 := by omega
  have a7 : 716800000*b k ≤ 78*(78*(78*(78*(78*(78*(78*(k)/100)/100)/100)/100)/100)/100)/100 := by omega
  exact a7

theorem height {k z : Nat} (hk : 2000≤k) (pos : 0<z) (lo : k≤z.log2)
    (hi : z.log2≤k+5) (good : Mer489.seq 7 k z=false) :
    4*((orbit z (time k)).log2+1) ≤ k := by
  have g := (Mer489.height 7 pos lo good).2
  have c := (clock hk).1
  unfold time at c ⊢
  omega

theorem terminal {k z : Nat} (hk : 2000≤k) (pos : 0<z) (lo : k≤z.log2)
    (hi : z.log2≤k+5) (good : Mer489.seq 7 k z=false) :
    orbit z (time k) < 2^(k/4) := by
  have g := height hk pos lo hi good
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem physical {k h : Nat} (hk : 2000≤k) (lo : k≤h) (hi : h≤k+5) :
    2^(16*b k)*(band (failAt k) h).length ≤ 3*(k+7)^2*2^h := by
  have cost : 350000*(2^7*(16*b k)) ≤ Mer489.last 7 k := by
    have := budget k
    omega
  apply Nat.le_trans _ (Mer489.uniform 7 lo hi cost)
  apply Nat.mul_le_mul_left
  rw [Mer482.length,Mer482.length]
  apply Mer466.mono
  intro j hj hit
  have pos : 0<2^h+j := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right ..)
  have level := Mer472.level h j hj
  cases e : Mer489.seq 7 k (2^h+j) with
  | true => rfl
  | false =>
    exact False.elim (Nat.not_lt_of_ge (of_decide_eq_true hit)
      (terminal hk pos (by omega) (by omega) e))

end Mer490
