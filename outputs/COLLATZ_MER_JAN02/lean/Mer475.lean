import Mer474
namespace Mer475
open TerrasClock Mer422 Mer474

def cell (k q r : Nat) := 3^q * (hist k q r)^2
def term (k w : Nat) := w * (fiber k w)^2
def pair (k q r : Nat) := term k (3^q+r) + term k (2*3^q+r)
def E (k : Nat) := total (k+1) (fun q => total (3^q) (cell k q))
def G (k : Nat) := total (k+1) (fun q => total (3^q) (pair k q))

theorem overhead (x k : Nat) :
    3*additive x k + 3^oddCount x k ≤ 2^k*3^oddCount x k := by
  induction k with
  | zero => simp [additive,oddCount]
  | succ k ih =>
    have p : 2^k ≤ 2^k*3^oddCount x k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    by_cases h : orbit x k%2=1
    · simp only [additive,oddCount,if_pos h,Nat.pow_succ]
      rw [show 2^k*2*(3^oddCount x k*3)=6*(2^k*3^oddCount x k) by
        rw [show 6=2*3 by decide]; ac_rfl]
      omega
    · simp only [additive,oddCount,if_neg h,Nat.add_zero,Nat.pow_succ]
      rw [Nat.mul_right_comm (2^k)]
      omega

theorem ceiling {x k : Nat} (hi : x<2^(k+1)) :
    3*orbit x k < 7*3^oddCount x k := by
  rw [Nat.pow_succ] at hi
  have a := Nat.mul_lt_mul_of_pos_left hi (show 0<3^oddCount x k from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm,← Nat.mul_assoc (2^k)] at a
  have positive : 0<3^oddCount x k := Nat.pow_pos (by decide)
  have b := overhead x k
  apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
  rw [Nat.mul_left_comm (2^k) 3,exact_book,Nat.mul_left_comm (2^k) 7]
  omega

theorem charged (k q w : Nat) (hw : Band q w) :
    3*term k w ≤ 7*3^q*(fiber k w)^2 := by
  by_cases zero : fiber k w=0
  · simp [term,zero]
  have present : ((List.range (2^k)).filter (fun j => decide (orbit (2^k+j) k=w))) ≠ [] := by
    intro eq
    apply zero
    unfold fiber count
    rw [eq]
    rfl
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hj
  have hj' := List.mem_range.mp mem
  have hi : 2^k+j<2^(k+1) := by rw [Nat.pow_succ]; omega
  have loc := locate (Nat.le_add_right _ _) hi
  have eq := of_decide_eq_true hit
  rw [eq] at loc
  have h := ceiling hi
  rw [eq,Mer474.unique loc hw] at h
  unfold term
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_of_lt h)

theorem squares (x y : Nat) :
    x^2+y^2 ≤ (x+y)^2 ∧ (x+y)^2 ≤ 2*(x^2+y^2) := by
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_comm y x]
  rcases Nat.le_total x y with h|h
  · have a := Nat.mul_le_mul_left (y-x) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm y x] at a
    have := Nat.mul_le_mul_right x h
    rw [Nat.mul_comm y x] at this
    have := Nat.mul_le_mul_right y h
    omega
  · have a := Nat.mul_le_mul_left (x-y) h
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm y x] at a
    have yy := Nat.mul_le_mul_right y h
    have xx := Nat.mul_le_mul_right x h
    rw [Nat.mul_comm y x] at xx
    omega

theorem localBounds (k q r : Nat) (hr : r<3^q) :
    cell k q r ≤ 2*pair k q r ∧ 3*pair k q r ≤ 7*cell k q r := by
  let x := 3^q+r
  let y := 2*3^q+r
  have hx : Band q x := by unfold Band x; rw [Nat.pow_succ]; omega
  have hy : Band q y := by unfold Band y; rw [Nat.pow_succ]; omega
  have s := squares (fiber k x) (fiber k y)
  unfold cell pair
  rw [histogram k q r hr]
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_left _ s.2)
    rw [Nat.mul_left_comm (3^q) 2,Nat.mul_add (3^q)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hx.1)
      (Nat.mul_le_mul_right _ hy.1))
  · rw [Nat.mul_add 3]
    apply Nat.le_trans (Nat.add_le_add (charged k q x hx) (charged k q y hy))
    rw [← Nat.mul_add,← Nat.mul_assoc 7]
    exact Nat.mul_le_mul_left _ s.1

theorem sumPair (N : Nat) (f g : Nat → Nat)
    (h : ∀ i<N, f i ≤ 2*g i ∧ 3*g i ≤ 7*f i) :
    total N f ≤ 2*total N g ∧ 3*total N g ≤ 7*total N f := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [Mer422.succ,Mer422.succ]
    omega

theorem compare (k : Nat) : E k ≤ 2*G k ∧ 3*G k ≤ 7*E k := by
  unfold E G
  apply sumPair
  intro q _
  exact sumPair _ _ _ (localBounds k q)

end Mer475
