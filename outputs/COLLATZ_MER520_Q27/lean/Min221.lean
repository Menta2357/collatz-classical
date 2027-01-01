import Std
namespace Min221
theorem window (k a l d y : Nat) (form : y+1=3^k*2^a)
    (div : 3^d ∣ 2^l*y+1)
    (price : 2^(k+3)*3^d > 2^(d+l)*3^(k+2)) :
    ∃ q, d=k+q ∧ 0<l ∧ l<q ∧ q<a ∧ 3^k ∣ 2^l-1 := by
  have two : ∀ n : Nat, 3^n ≤ 2^n*2^n := by
    intro n; rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have lt : k<d := by
    apply Classical.byContradiction; intro h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show d≤k by omega)
    simp only [Nat.pow_add] at price
    have le := Nat.mul_le_mul (Nat.pow_le_pow_left (show 2≤3 by decide) b)
      (show 2^3 ≤ 2^l*3^2 from Nat.le_trans (by decide : 2^3≤1*3^2) (Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide))))
    have hh := Nat.mul_le_mul_left (2^d*3^d) le
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hh price
    exact (Nat.not_lt_of_ge hh) price
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have p : 8*3^q > 2^q*2^l*9 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k*3^k)
    simp only [Nat.pow_add,show 2^3=8 by decide,show 3^2=9 by decide,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at price ⊢
    exact price
  have lq : l<q := by
    apply Classical.byContradiction; intro h
    have hh := Nat.le_trans (two q) (Nat.mul_le_mul_left (2^q) (Nat.pow_le_pow_right (by decide) (show q≤l by omega)))
    omega
  have u := Nat.le_of_dvd (show 0<2^l*y+1 by omega) div
  rw [Nat.pow_add] at u
  have v : 3^q ≤ 2^l*2^a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^k from Nat.pow_pos (by decide))
    rw [Nat.mul_left_comm,← form,Nat.mul_add,Nat.mul_one]
    have := Nat.one_le_pow l 2 (by decide);omega
  have qa : q<a := by
    apply Classical.byContradiction; intro h
    have hh := Nat.le_trans v (Nat.mul_le_mul_left (2^l) (Nat.pow_le_pow_right (by decide) (show a≤q by omega)))
    rw [Nat.mul_comm] at hh
    omega
  have dv : 3^k ∣ 2^l*y+1 := Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : k≤k+q)) div
  have dm : 3^k ∣ 2^l*(y+1) := by rw [form,Nat.mul_left_comm];exact Nat.dvd_mul_right _ _
  have hl : 0<l := by
    cases l with
    | succ => omega
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul,form,Nat.pow_add] at div
      have h := Nat.dvd_of_mul_dvd_mul_left (show 0<3^k from Nat.pow_pos (by decide)) div
      have g : 3 ∣ 2^a := Nat.dvd_trans (show 3 ∣ 3^q by simpa using Nat.pow_dvd_pow 3 (by omega : 1≤q)) h
      have bad : ∀ n : Nat, 2^n%3≠0 := by
        intro n
        induction n with
        | zero => decide
        | succ n ih => rw [Nat.pow_succ,Nat.mul_mod];omega
      exact False.elim (bad a (Nat.mod_eq_zero_of_dvd g))
  refine ⟨q,rfl,hl,lq,qa,?_⟩
  have := Nat.dvd_sub dm dv
  rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_add_left] at this
  exact this
end Min221
