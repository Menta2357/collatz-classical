import Mer475

namespace Mer476
open TerrasClock Mer422 Mer474 Mer475

theorem upper (k L x : Nat) (hx : x<L*2^k) :
    orbit x k < L*3^oddCount x k := by
  induction k generalizing L x with
  | zero => simpa [orbit,oddCount] using hx
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hx
    rw [Nat.add_comm k 1,orbit_add,oddCount_add,show oddCount x 1 = (if x%2=1 then 1 else 0) by simp [oddCount,orbit]]
    change orbit (shortcut x) k < L*3^((if x%2=1 then 1 else 0)+oddCount (shortcut x) k)
    split
    next h =>
      have s : shortcut x < 3*L*2^k := by
        rw [Nat.mul_assoc,shortcut,if_pos h]
        omega
      rw [Nat.pow_add,Nat.pow_one,← Nat.mul_assoc,Nat.mul_comm L 3]
      exact ih _ _ s
    next h =>
      rw [Nat.zero_add]
      apply ih
      rw [shortcut,if_neg h]
      omega

theorem sharp (k L x : Nat) (hx : x+1=L*2^k) :
    orbit x k+1=L*3^k ∧ oddCount x k=k := by
  induction k generalizing L x with
  | zero => simp [orbit,oddCount] at hx ⊢; exact hx
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at hx
    have h : x%2=1 := by omega
    have s : shortcut x+1=3*L*2^k := by
      rw [Nat.mul_assoc,shortcut,if_pos h]
      omega
    obtain ⟨a,b⟩ := ih _ _ s
    rw [Nat.add_comm k 1,orbit_add,oddCount_add,show oddCount x 1 = (if x%2=1 then 1 else 0) by simp [oddCount,orbit]]
    change orbit (shortcut x) k+1=L*3^(1+k) ∧
      (if x%2=1 then 1 else 0)+oddCount (shortcut x) k=1+k
    rw [a,b,if_pos h,Nat.pow_add,Nat.pow_one]
    exact ⟨by ac_rfl,rfl⟩

theorem empty (k q r : Nat) (hr : r<3^q) :
    fiber k (2*3^q+r)=0 := by
  let w := 2*3^q+r
  have hw : Band q w := by unfold Band w; rw [Nat.pow_succ]; omega
  have none : ((List.range (2^k)).filter (fun j => decide (orbit (2^k+j) k=w)))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hj
    have lt := List.mem_range.mp mem
    have hi : 2^k+j<2^(k+1) := by rw [Nat.pow_succ]; omega
    have loc := locate (Nat.le_add_right _ _) hi
    have bound := upper k 2 (2^k+j) (by omega)
    have eq := of_decide_eq_true hit
    rw [eq] at loc
    rw [eq,Mer474.unique loc hw] at bound
    unfold w at bound
    omega
  change List.length _ = 0
  rw [none]
  rfl

theorem exactFiber (k q r : Nat) (hr : r<3^q) :
    hist k q r = fiber k (3^q+r) := by
  rw [histogram k q r hr,empty k q r hr,Nat.add_zero]

theorem localBounds (k q r : Nat) (hr : r<3^q) :
    cell k q r ≤ pair k q r ∧ pair k q r ≤ 2*cell k q r := by
  unfold cell pair term
  rw [exactFiber k q r hr,empty k q r hr]
  simp only [Nat.pow_two,Nat.mul_zero,Nat.add_zero,← Nat.mul_assoc 2 (3^q)]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem sumPair (N : Nat) (f g : Nat → Nat)
    (h : ∀ i<N, f i≤g i ∧ g i≤2*f i) :
    total N f ≤ total N g ∧ total N g ≤ 2*total N f := by
  induction N with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    rw [Mer422.succ,Mer422.succ]
    omega

theorem compare (k : Nat) : E k ≤ G k ∧ G k ≤ 2*E k := by
  unfold E G
  apply sumPair
  intro q _
  exact sumPair _ _ _ (localBounds k q)

end Mer476
