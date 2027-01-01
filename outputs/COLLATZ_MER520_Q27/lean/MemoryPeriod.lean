import MemoryRatio
namespace MemoryRecord
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 16384

/-- 306/485 and 665/1054 are Farey neighbours. No numerical logs. -/
theorem period_bound {x q : Nat} (start : 131072 ≤ x) (low : ∀ j, x ≤ orbit x j)
    (pos : 0<q) (cycle : orbit x q=x) :
    1539 ≤ q ∧ 971 ≤ oddCount x q := by
  have gt := sharp start low q pos
  have book := TerrasClock.exact_book x q
  rw [cycle] at book
  have weak : 3^(oddCount x q) ≤ 2^q :=
    Nat.le_of_mul_le_mul_right (by omega : 3^(oddCount x q)*x ≤ 2^q*x) (by omega)
  generalize oddCount x q=p at *
  have lt : 1054*p < 665*q := by
    apply Nat.lt_of_not_ge
    intro ge
    have left := Nat.pow_lt_pow_left (by decide : 2^1054 < 3^665) (Nat.ne_of_gt pos)
    have right := Nat.pow_le_pow_left weak 1054
    have mid := Nat.pow_le_pow_right (by decide : 0 < (3:Nat)) ge
    rw [←Nat.pow_mul,←Nat.pow_mul] at left right
    rw [Nat.mul_comm p 1054,Nat.mul_comm q 1054] at right
    exact (Nat.not_lt_of_ge (Nat.le_trans mid right)) left
  omega

/-- No infinite segment with distinct states is trapped in a bounded interval. -/
theorem above_or_repeat {v : Nat} (limit : Nat) :
    (∃ i j, i<j ∧ orbit v i = orbit v j) ∨ (∃ t, ∀ j, t≤j → limit < orbit v j) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro norep
  have eventually : ∀ B : Nat, ∃ t, ∀ j, t≤j → B ≤ orbit v j := by
    intro B
    induction B with
    | zero => exact ⟨0,fun j _ => Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨t,lo⟩ := ih
      by_cases exists_eq : ∃ j, t≤j ∧ orbit v j=B
      · obtain ⟨j,_,hj⟩ := exists_eq
        refine ⟨j+1,?_⟩
        intro s hs
        have ne : orbit v j ≠ orbit v s := fun e => norep ⟨j,s,by omega,e⟩
        have := lo s (by omega)
        omega
      · exact ⟨t,fun j h => Nat.lt_of_le_of_ne (lo j h) (fun e => exists_eq ⟨j,h,e.symm⟩)⟩
  exact eventually (limit+1)
end MemoryRecord
