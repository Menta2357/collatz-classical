import ShadowShift
namespace MCMinimum
open TerrasClock (orbit shortcut oddCount orbit_add oddCount_add)
set_option maxHeartbeats 2000000

theorem count_le (x n : Nat) : oddCount x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [oddCount]; split <;> omega

/-- Two extreme placements of the even steps. -/
theorem envelope (x n : Nat) :
    3^oddCount x n * (x+1) ≤ 2^n * (orbit x n+1) ∧
    2^n * (orbit x n+1) ≤ 3^oddCount x n * (x+2^(n-oddCount x n)) := by
  induction n with
  | zero => simp [oddCount,orbit]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih
    have e := count_le x n
    by_cases o : orbit x n%2=1
    · have h : 2^(n+1)*(orbit x (n+1)+1)=3*(2^n*(orbit x n+1)) := by
        rw [Nat.pow_succ,orbit,Nat.mul_assoc,
          show 2*(shortcut (orbit x n)+1)=3*(orbit x n+1) by
            have := TerrasClock.shortcut_odd o; omega]
        ac_rfl
      rw [h,oddCount,if_pos o,Nat.pow_succ 3,Nat.succ_sub_succ_eq_sub,
        Nat.mul_comm (3^oddCount x n),Nat.mul_assoc,Nat.mul_assoc 3 (3^oddCount x n)]
      exact ⟨Nat.mul_le_mul_left _ lo,Nat.mul_le_mul_left _ hi⟩
    · have h : 2^(n+1)*(orbit x (n+1)+1)=2^n*(orbit x n+1)+2^n := by
        rw [Nat.pow_succ,orbit,Nat.mul_assoc,
          show 2*(shortcut (orbit x n)+1)=orbit x n+1+1 by
            have := TerrasClock.shortcut_even (by omega : orbit x n%2=0); omega,
          Nat.mul_add _ (orbit x n+1),Nat.mul_one]
      have inc : 2^n ≤ 3^oddCount x n*2^(n-oddCount x n) := by
        have h2 := Nat.mul_le_mul_right (2^(n-oddCount x n))
          (Nat.pow_le_pow_left (by decide : 2≤3) (oddCount x n))
        rwa [←Nat.pow_add,Nat.add_sub_of_le e] at h2
      rw [h,oddCount,if_neg o,Nat.add_zero,show n+1-oddCount x n=n-oddCount x n+1 by omega,
        Nat.pow_succ 2, Nat.mul_two,←Nat.add_assoc,Nat.mul_add _ (x+_)]
      exact ⟨Nat.le_trans lo (Nat.le_add_right _ _),Nat.add_le_add hi inc⟩

theorem noAll {w m l : Nat} (hit : orbit w l+1=3^(m+1)) (all : oddCount w l=l) :
    l ≤ m+1 := by
  have H := envelope w l
  rw [all,hit,Nat.sub_self,Nat.pow_zero] at H
  have eq := Nat.le_antisymm H.2 H.1
  apply Nat.le_of_not_gt
  intro bad
  have dvd : 3^(m+1+1) ∣ 2^l*3^(m+1) := by
    rw [eq]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 bad) (Nat.dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := dvd
  rw [Nat.pow_succ 3 (m+1),Nat.mul_comm (2^l),Nat.mul_assoc] at ht
  have div := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) ht
  have mod : ∀ a : Nat, 2^a % 3 ≠ 0 := by
    intro a
    induction a with
    | zero => decide
    | succ a ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      omega
  exact mod l (by rw [div]; omega)

theorem loss (d : Nat) : 9*2^(d+1)<13*3^d+9 := by
  cases d with
  | zero => decide
  | succ n =>
    suffices h : 9*2^(n+1+1) ≤ 13*3^(n+1) by omega
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ 2 (n+1+1),Nat.pow_succ 3 (n+1)]
      omega

/-- Every length-(m+4) input to the top is in a narrow interval controlled
    by its deficit in odd steps relative to the four-step predecessor. -/
theorem band {w m x : Nat} (shape : 2^(m+4)=9*x+13)
    (hit : orbit w (m+4)+1=3^(m+1)) :
    oddCount w (m+4) ≤ m+3 ∧ ∃ d, oddCount w (m+4)+d=m+3 ∧
       3^d*x ≤ w ∧ 9*(w+1) ≤ 9*(3^d*x)+13*3^d := by
  have hp := count_le w (m+4)
  have p : oddCount w (m+4)≤m+3 := by
    apply Nat.le_of_not_gt
    intro g
    have := noAll hit (by omega)
    omega
  obtain ⟨d,hd⟩ : ∃ d, oddCount w (m+4)+d=m+3 := ⟨_,Nat.add_sub_of_le p⟩
  refine ⟨p,d,hd,?_⟩
  have h := envelope w (m+4)
  rw [hit,shape,show m+4-oddCount w (m+4)=d+1 by omega] at h
  have eq : 9*((9*x+13)*3^(m+1))=3^oddCount w (m+4)*((9*x+13)*3^d) := by
    calc
      _ = (9*x+13)*3^(m+3) := by
        rw [show m+3=m+1+2 by omega,Nat.pow_add _ (m+1),show 3^2=9 by decide]
        ac_rfl
      _ = _ := by rw [←hd, Nat.pow_add]; ac_rfl
  have lo := Nat.mul_le_mul_left 9 h.1
  have hi := Nat.mul_le_mul_left 9 h.2
  rw [eq,Nat.mul_left_comm 9] at lo hi
  have low := Nat.le_of_mul_le_mul_left lo (Nat.pow_pos (by decide : 0<3))
  have high := Nat.le_of_mul_le_mul_left hi (Nat.pow_pos (by decide : 0<3))
  rw [Nat.add_mul, Nat.mul_assoc 9,Nat.mul_comm x] at low high
  have := loss d
  omega

end MCMinimum
