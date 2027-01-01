import Mer422

namespace Mer439
open TerrasClock

def Stays (x U n : Nat) := ∀ i≤n, x≤orbit U i

theorem physical {x U n : Nat} (hx : 128≤x) (h : Stays x U n) :
    128^oddCount U n * 2^n * orbit U n ≤ 385^oddCount U n * U := by
  induction n with
  | zero => simp [oddCount,orbit]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have low := h n (by omega)
    rw [oddCount,orbit_succ,Nat.pow_succ 2]
    split
    next ho =>
      have step : 128*(2*shortcut (orbit U n)) ≤ 385*orbit U n := by
        rw [shortcut_odd ho]
        omega
      rw [Nat.pow_succ 128,Nat.pow_succ 385]
      calc
        _ = (128^oddCount U n * 2^n)*(128*(2*shortcut (orbit U n))) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ step
        _ = 385*(128^oddCount U n * 2^n * orbit U n) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ prev
        _ = _ := by ac_rfl
    next he =>
      rw [Nat.add_zero,← Nat.mul_assoc _ (2^n),Nat.mul_assoc _ 2,shortcut_even (by omega)]
      exact prev

theorem pad {q N : Nat} (h : 128^q*N≤385^q) (d : Nat) :
    128^(q+d)*N≤385^(q+d) := by
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

theorem threshold {x U b h : Nat} (hx : 128≤x) (pb : 0<b)
    (price : U≤3^h*x) (stay : Stays x U (8*b)) :
    5*b < oddCount U (8*b)+h := by
  let q := oddCount U (8*b)
  have raw : 128^q*2^(8*b) ≤ 385^q*3^h := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<x by omega)
    rw [Nat.mul_assoc (385^q)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (stay _ (Nat.le_refl _)))
      (Nat.le_trans (physical hx stay) (Nat.mul_le_mul_left _ price))
  have top : 128^(q+h)*2^(8*b) ≤ 385^(q+h) := by
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ raw
      _ = 385^q*(3*128)^h := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le bad
  have contra := pad top d
  change 5*b=q+h+d at hd
  rw [← hd,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow] at contra
  exact Nat.not_lt_of_ge contra (Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt pb))

def weight (n q : Nat) := 5^q*3^(n-q)

theorem weightBound {b q h : Nat} (le : q≤8*b) (more : 5*b<q+h) :
    5*3^h*84375^b ≤ 3*5^h*weight (8*b) q := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le more
  have e : q+h=5*b+1+d := hd
  have f : h+3*b=1+(8*b-q)+d := by omega
  calc
    _ = 5^(5*b+1)*3^(h+3*b) := by
      rw [Nat.pow_succ,Nat.pow_add 3,Nat.pow_mul,Nat.pow_mul,
        show 84375=5^5*3^3 by decide,Nat.mul_pow]
      ac_rfl
    _ = 5^(5*b+1)*3^(1+(8*b-q))*3^d := by rw [f,Nat.pow_add 3 _ d,Nat.mul_assoc]
    _ ≤ 5^(5*b+1)*3^(1+(8*b-q))*5^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 5^(q+h)*3^(1+(8*b-q)) := by rw [e,Nat.pow_add 5 _ d]; ac_rfl
    _ = _ := by unfold weight; rw [Nat.pow_add,Nat.pow_add 3,Nat.pow_one]; ac_rfl

theorem charge {x U b h : Nat} (hx : 128≤x) (pb : 0<b)
    (price : U≤3^h*x) (stay : Stays x U (8*b)) :
    5*3^h*84375^b ≤ 3*5^h*weight (8*b) (oddCount U (8*b)) := by
  apply weightBound _ (threshold hx pb price stay)
  generalize 8*b=n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [oddCount]; split <;> omega

open Mer422

theorem totalWeight (k y D : Nat) (od : D%2=1) (f : Nat → Nat) (c : Nat)
    (value : ∀ s≤k, f s=c*weight k s) : tally k y D f = c*8^k := by
  induction k generalizing y D f c with
  | zero =>
    have h := value 0 (Nat.le_refl _)
    simpa [tally,total,List.range_succ,oddCount,weight] using h
  | succ k ih =>
    have branch (z : Nat) :
        tally k (shortcut z) (slope z D) (fun s => f (z%2+s)) =
          c*(if z%2=1 then 5 else 3)*8^k := by
      apply ih _ _ (slopeOdd _ _ od)
      intro s hs
      rw [value _ (by omega)]
      unfold weight
      split
      next h =>
        rw [h,show k+1-(1+s)=k-s by omega,Nat.pow_add 5,Nat.pow_one]
        ac_rfl
      next h =>
        rw [show z%2=0 by omega,Nat.zero_add,show k+1-s=k-s+1 by omega,Nat.pow_succ]
        ac_rfl
    rw [branches,branch,branch,Nat.pow_succ,← Nat.add_mul,← Nat.mul_add]
    have eq : (if y%2=1 then 5 else 3)+(if (y+D)%2=1 then 5 else 3)=8 := by
      split <;> split <;> omega
    rw [eq]
    ac_rfl

theorem period (k y D : Nat) (od : D%2=1) :
    tally k y D (weight k) = 8^k := by
  simpa using totalWeight k y D od (weight k) 1 (by simp)

theorem sumBound (N C : Nat) (P : Nat → Bool) (f g : Nat → Nat)
    (point : ∀ i, P i=true → C≤9*f i+25*g i) :
    C*count N P ≤ 9*total N f+25*total N g := by
  rw [asTotal]
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Mer422.succ,Nat.mul_add C]
    split
    next h => have := point N h; omega
    next => omega

def Miss (b i : Nat) := Stays (2*i+1) (3*i+2) (8*b) ∨ Stays (2*i+1) (27*i+20) (8*b)

noncomputable def bad (b a D u : Nat) : Bool := by
  classical
  exact decide (Miss b (a+D*u))

theorem doubleBound {b a D : Nat} (pb : 0<b) (ha : 64≤a) (od : D%2=1) :
    9*84375^b*count (2^(8*b)) (bad b a D) ≤ 34*8^(8*b) := by
  let f := fun u => weight (8*b) (oddCount (3*a+2+3*D*u) (8*b))
  let g := fun u => weight (8*b) (oddCount (27*a+20+27*D*u) (8*b))
  have p : total (2^(8*b)) f = 8^(8*b) := period _ _ (3*D) (by omega)
  have q : total (2^(8*b)) g = 8^(8*b) := period _ _ (27*D) (by omega)
  suffices h : 9*84375^b*count (2^(8*b)) (bad b a D) ≤
      9*total (2^(8*b)) f+25*total (2^(8*b)) g by omega
  apply sumBound
  intro u hu
  simp only [bad,decide_eq_true_eq,Miss] at hu
  unfold f g
  rw [show 3*a+2+3*D*u=3*(a+D*u)+2 by rw [Nat.mul_add,Nat.mul_assoc]; omega,
      show 27*a+20+27*D*u=27*(a+D*u)+20 by rw [Nat.mul_add,Nat.mul_assoc]; omega]
  rcases hu with h|h
  · have := charge (h:=1) (by omega) pb (by omega) h
    omega
  · have := charge (h:=3) (by omega) pb (by omega) h
    omega

end Mer439
