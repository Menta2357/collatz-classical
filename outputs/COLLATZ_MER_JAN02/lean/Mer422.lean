import TerrasClock

open TerrasClock
namespace Mer422

def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem succ (n : Nat) (f : Nat → Nat) :
    total (n+1) f = total n f + f n := by
  have app (xs : List Nat) (v : Nat) : (xs ++ [v]).sum = xs.sum + v := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih,Nat.add_assoc]
  simp [total,List.range_succ,app]

theorem splitSum (n : Nat) (f : Nat → Nat) :
    total (2*n) f = total n (fun i => f (2*i)) + total n (fun i => f (2*i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,succ,succ,ih,succ n,succ n]
    omega

def tally (k y D : Nat) (f : Nat → Nat) :=
  total (2^k) (fun u => f (oddCount (y+D*u) k))

def slope (y D : Nat) := if y%2=1 then 3*D else D

theorem slopeOdd (y D : Nat) (odd : D%2=1) : slope y D%2=1 := by
  unfold slope
  split <;> omega

theorem digit (y D u k : Nat) :
    oddCount (y+D*(2*u)) (k+1) =
    (y%2) + oddCount (shortcut y + slope y D*u) k := by
  rw [Nat.mul_left_comm D 2, Nat.add_comm k 1, oddCount_add]
  have parity : (y+2*(D*u))%2=y%2 := by omega
  have step : orbit (y+2*(D*u)) 1 = shortcut y+slope y D*u := by
    change shortcut (y+2*(D*u)) = _
    unfold shortcut slope
    rw [parity]
    split <;> try rw [Nat.mul_assoc 3 D u]
    all_goals omega
  rw [step,oddCount,oddCount,orbit,parity]
  split <;> omega

theorem branches (k y D : Nat) (f : Nat → Nat) :
    tally (k+1) y D f =
      tally k (shortcut y) (slope y D) (fun s => f (y%2+s)) +
      tally k (shortcut (y+D)) (slope (y+D) D) (fun s => f ((y+D)%2+s)) := by
  unfold tally
  rw [Nat.pow_succ,Nat.mul_comm (2^k),splitSum]
  have shift (i : Nat) : y+D*(2*i+1)=y+D+D*(2*i) := by
    rw [Nat.mul_succ]; omega
  simp only [shift,digit]

theorem mirror (k y D z E : Nat) (f g : Nat → Nat)
    (od : D%2=1) (oe : E%2=1) (matchFG : ∀ i j, i+j=k → f i=g j) :
    tally k y D f = tally k z E g := by
  induction k generalizing y D z E f g with
  | zero => exact matchFG 0 0 rfl
  | succ k ih =>
    rw [branches,branches k z]
    by_cases h : y%2=z%2
    · rw [Nat.add_comm (tally k (shortcut z) _ _)]
      congr 1 <;> apply ih _ _ _ _ _ _ (slopeOdd _ _ od) (slopeOdd _ _ oe) <;>
        intro i j ij <;> apply matchFG <;> omega
    · congr 1 <;> apply ih _ _ _ _ _ _ (slopeOdd _ _ od) (slopeOdd _ _ oe) <;>
        intro i j ij <;> apply matchFG <;> omega

def count (n : Nat) (P : Nat → Bool) := ((List.range n).filter P).length

theorem asTotal (n : Nat) (P : Nat → Bool) :
    count n P = total n (fun u => if P u then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ,← ih]
    cases h : P n <;> simp [count,List.range_succ,h]

theorem balance (n : Nat) (f : Nat → Nat) (k : Nat) :
    total n (fun i => if 2*f i ≤ k then 1 else 0) +
    total n (fun i => if k ≤ 2*f i then 1 else 0) =
    n + total n (fun i => if 2*f i = k then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ,succ,succ]
    split <;> split <;> split <;> omega

def good (k y D a : Nat) (u : Nat) := decide (2*oddCount (y+D*(a+u)) k ≤ k)
def tie (k y D a : Nat) (u : Nat) := decide (2*oddCount (y+D*(a+u)) k = k)

theorem exactHalf (k y D a : Nat) (od : D%2=1) :
    2*count (2^k) (good k y D a) = 2^k + count (2^k) (tie k y D a) := by
  have eq := mirror k (y+D*a) D (y+D*a) D
    (fun s => if 2*s ≤ k then 1 else 0) (fun s => if k ≤ 2*s then 1 else 0)
    od od (by intro i j ij; dsimp; split <;> split <;> omega)
  unfold tally at eq
  have h := balance (2^k) (fun u => oddCount (y+D*a+D*u) k) k
  rw [← eq,← Nat.two_mul] at h
  rw [asTotal, asTotal]
  simp only [good,tie,decide_eq_true_eq,Nat.mul_add,← Nat.add_assoc]
  exact h

theorem half (k y D a : Nat) (od : D%2=1) :
    2^k ≤ 2*count (2^k) (good k y D a) := by
  rw [exactHalf k y D a od]
  omega

end Mer422
