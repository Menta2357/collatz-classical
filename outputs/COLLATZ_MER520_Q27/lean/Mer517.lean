import TerrasClock

namespace Mer517
open TerrasClock

def NoReturn (E n : Nat) : Prop := ∀ p, 0<p → p≤n → orbit E p≠E

private theorem ordered {z E n u v : Nat} (free : NoReturn E n)
    (hu : orbit z u=E) (hv : orbit z v=E) (bound : v≤n) : ¬u<v := by
  intro lt
  apply free (v-u) (by omega) (by omega)
  rw [←hu,←orbit_add,show u+(v-u)=v by omega,hv,hu]

theorem rectangle {x y a b E : Nat} (hx : orbit x a=E) (hy : orbit y b=E)
    (prev : orbit x (a-1)≠orbit y (b-1)) (free : NoReturn E (max a b))
    {i j : Nat} (hi : i≤a) (hj : j≤b) (eq : orbit x i=orbit y j) :
    i=a ∧ j=b := by
  have u : orbit (orbit x i) (a-i)=E := by
    rw [←orbit_add,show i+(a-i)=a by omega,hx]
  have v : orbit (orbit x i) (b-j)=E := by
    rw [eq,←orbit_add,show j+(b-j)=b by omega,hy]
  have h1 := ordered free u v (by omega)
  have h2 := ordered free v u (by omega)
  by_cases done : i=a
  · omega
  · exfalso
    apply prev
    rw [show a-1=i+(a-i-1) by omega,show b-1=j+(a-i-1) by omega,
      orbit_add x i,orbit_add y j,eq]

theorem additiveBound (E p : Nat) : additive E p+2^p≤3^p := by
  induction p with
  | zero => simp [additive]
  | succ p ih =>
    rw [additive,Nat.pow_succ,Nat.pow_succ]
    split <;> omega

private theorem oddPower (q : Nat) : 3^q%2=1 := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ]; omega

theorem noReturn {E n : Nat} (large : 3^n<E) : NoReturn E n := by
  intro p hp le cycle
  have book := exact_book E p
  rw [cycle] at book
  have c := additiveBound E p
  have bound : 3^p≤3^n := Nat.pow_le_pow_right (by decide) le
  have even : 2^p%2=0 := by
    rw [show p=p-1+1 by omega,Nat.pow_succ]
    omega
  have odd := oddPower (oddCount E p)
  by_cases h : 2^p≤3^(oddCount E p)
  · have step := Nat.mul_le_mul_right E (show 2^p+1≤3^(oddCount E p) by omega)
    rw [Nat.add_mul,Nat.one_mul] at step
    have tiny := Nat.le_trans step (Nat.le_add_right _ (additive E p))
    rw [←book] at tiny
    exact (Nat.not_lt_of_ge tiny) (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) large))
  · have step := Nat.mul_le_mul_right E (show 3^(oddCount E p)+1≤2^p by omega)
    rw [Nat.add_mul,Nat.one_mul] at step
    rw [book] at step
    have low := Nat.le_of_add_le_add_left step
    exact (Nat.not_lt_of_ge low) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans c bound)) large)

theorem largeRectangle {x y a b E : Nat} (hx : orbit x a=E) (hy : orbit y b=E)
    (prev : orbit x (a-1)≠orbit y (b-1)) (large : 3^(max a b)<E)
    {i j : Nat} (hi : i≤a) (hj : j≤b) (eq : orbit x i=orbit y j) :
    i=a ∧ j=b :=
  rectangle hx hy prev (noReturn large) hi hj eq

end Mer517
