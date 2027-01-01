import Mer468
namespace Mer469
open TerrasClock Mer422 Mer465

def weight (n q : Nat) := 501^q*499^(n-q)
def D0 := 501^501*499^499
def high (n a D i : Nat) := decide (Q n < oddCount (a+D*i) n)

set_option exponentiation.threshold 1100
theorem exactPrice : 1001*500^1000 < 999*D0 := by decide

theorem floorPrice (n q : Nat) (h : Q n < q) :
    D0^n ≤ (weight n q)^1000 := by
  unfold Q at h
  let d := q*1000-501*n
  have a : q*1000=501*n+d := by unfold d; omega
  have b : 499*n≤d+(n-q)*1000 := by omega
  unfold D0 weight
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_mul,a,Nat.pow_add]
  calc
    _ ≤ 501^(501*n)*499^(d+(n-q)*1000) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) b)
    _ ≤ _ := by
      rw [Nat.pow_add 499,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem price (n q : Nat) (h : Q n < q) :
    1001^(n/1000)*500^n ≤ 999^(n/1000)*weight n q := by
  let m := n/1000
  have w : 1001^n*(500^1000)^n ≤ 999^n*(weight n q)^1000 := by
    rw [← Nat.mul_pow]
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt exactPrice) n)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (floorPrice n q h)
  have cut : m*1000 + n%1000=n := by unfold m; omega
  have e : 1001^(m*1000)*(500^1000)^n ≤ 999^(m*1000)*(weight n q)^1000 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<999^(n%1000) from Nat.pow_pos (by decide))
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add, Nat.add_comm (n%1000),cut]
    apply Nat.le_trans _ w
    apply Nat.mul_le_mul_right
    calc
      _ ≤ 1001^(n%1000)*1001^(m*1000) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← Nat.pow_add,Nat.add_comm,cut]
  have p : (1001^m*500^n)^1000 ≤ (999^m*weight n q)^1000 := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
        Nat.mul_comm n 1000,Nat.pow_mul 500]
    exact e
  exact Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge p (Nat.pow_lt_pow_left g (by decide)))

theorem totalWeight (k y D : Nat) (od : D%2=1) (f : Nat → Nat) (c : Nat)
    (value : ∀ s≤k, f s=c*weight k s) : tally k y D f = c*1000^k := by
  induction k generalizing y D f c with
  | zero =>
    have h := value 0 (Nat.le_refl _)
    simpa [tally,total,List.range_succ,oddCount,weight] using h
  | succ k ih =>
    have branch (z : Nat) :
        tally k (shortcut z) (slope z D) (fun s => f (z%2+s)) =
          c*(if z%2=1 then 501 else 499)*1000^k := by
      apply ih _ _ (slopeOdd _ _ od)
      intro s hs
      rw [value _ (by omega)]
      unfold weight
      split
      next h =>
        rw [h,show k+1-(1+s)=k-s by omega,Nat.pow_add 501,Nat.pow_one]
        ac_rfl
      next h =>
        rw [show z%2=0 by omega,Nat.zero_add,show k+1-s=k-s+1 by omega,Nat.pow_succ]
        ac_rfl
    rw [branches,branch,branch,Nat.pow_succ,← Nat.add_mul,← Nat.mul_add]
    have eq : (if y%2=1 then 501 else 499)+(if (y+D)%2=1 then 501 else 499)=1000 := by
      split <;> split <;> omega
    rw [eq]
    ac_rfl

theorem period (k y D : Nat) (od : D%2=1) :
    tally k y D (weight k) = 1000^k := by
  simpa using totalWeight k y D od (weight k) 1 (by simp)


theorem block (n a D : Nat) (od : D%2=1) :
    1001^(n/1000)*count (2^n) (high n a D) ≤ 999^(n/1000)*2^n := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<500^n from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm _ (999^_),← Nat.mul_pow,show 500*2=1000 by decide,
      ← period n a D od,asTotal]
  unfold tally
  generalize 2^n=N
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [Mer422.succ,Mer422.succ,Nat.mul_add (1001^_),Nat.mul_add (500^_),Nat.mul_add (999^_)]
    apply Nat.add_le_add ih
    split
    next h =>
      rw [Nat.mul_one,Nat.mul_comm]
      exact price n _ (of_decide_eq_true h)
    next => simp

theorem tail (n δ a D : Nat) (od : D%2=1) :
    1001^(n/1000)*count (2^(n+δ)) (high n a D) ≤ 999^(n/1000)*2^(n+δ) := by
  let P := fun j => high n (a+D*j) D
  have eq : P 0=high n a D := by simp [P]
  rw [Nat.pow_add,← eq]
  apply Mer463.blocks P
  · intro j i u
    simp only [P,high,Nat.mul_add,Nat.add_assoc]
  · intro j
    exact block n _ D od

def failAt (n δ z : Nat) :=
  decide (2^Mer468.goal (n+δ) ≤ orbit z (n+8*Mer466.u n))

def Bound (b δ D c : Nat) : Prop :=
  let n := 48*b+47
  let k := n+δ
  let m := n/1000
  1001^m*(276520501248^b*count (2^k) (fun i => failAt n δ (D*(2^k+i)+c))) ≤
    1001^m*(48*276520161280^b*2^k+276520501248^b*(56*2^(k-k/625))) +
    276520501248^b*(999^m*2^k)

theorem combine (b δ D c : Nat) (od : D%2=1) (old : Mer468.Bound b δ D c) :
    Bound b δ D c := by
  unfold Bound
  intro n k m
  let P := fun i => failAt n δ (D*(2^k+i)+c)
  let R := fun i => Mer468.miss n δ (D*(2^k+i)+c)
  have s := Mer462.union (2^k) P R (high n (D*2^k+c) D) (by
    intro i hi
    by_cases h : oddCount (D*(2^k+i)+c) n ≤ Q n
    · exact Or.inl (decide_eq_true ⟨h,of_decide_eq_true hi⟩)
    · right
      unfold high
      rw [Nat.add_right_comm (D*2^k),← Nat.mul_add]
      exact decide_eq_true (by omega))
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s))
  rw [Nat.mul_add (276520501248^b),Nat.mul_add (1001^m)]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ old)
  rw [Nat.mul_left_comm (1001^m)]
  exact Nat.mul_le_mul_left _ (tail n δ _ D od)

theorem arms (b δ : Nat) (hb : 6698≤b) (hd : δ≤47) :
    Bound b δ 3 2 ∧ Bound b δ 27 20 :=
  ⟨combine b δ 3 2 (by decide) (Mer468.arms b δ hb hd).1,
   combine b δ 27 20 (by decide) (Mer468.arms b δ hb hd).2⟩

end Mer469
