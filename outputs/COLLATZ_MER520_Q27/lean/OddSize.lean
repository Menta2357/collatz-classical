import DigitCut
namespace Incoming
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 2600000

theorem winningOdd {z r t j l d : Nat} (run : z+1=2^r*t) (cut : j≤r)
    (win : Win z j l d) :
    Block r j l t ∧ ∃ q, l<q ∧ 2^(q+l)<3^q ∧ 2^q<2^r*t := by
  obtain ⟨_,dvd,cost⟩ := win
  have clock : z+1=2^j*(2^(r-j)*t) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le cut,run]
  have shape := MCMinimum.oddRun _ _ _ clock
  rw [←Nat.mul_assoc] at shape
  rw [MCycle.allOdd run _ cut] at cost
  have dj : j<d := by
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
    have le : 2^a≤2^l*3^a := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) a)
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    have eq := Nat.mul_le_mul_left (2^d*3^d) le
    simp only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at eq cost
    exact Nat.not_lt_of_ge eq cost
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt dj)
  have cheap : 2^(q+l)<3^q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j*3^j)
    simp only [Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at cost ⊢
    exact cost
  have lq : l<q := by
    apply Nat.lt_of_not_ge
    intro h
    have lhs := Nat.pow_le_pow_left (by decide : 3≤2*2) q
    rw [Nat.mul_pow, ←Nat.pow_add] at lhs
    exact Nat.not_lt_of_ge (Nat.le_trans lhs
      (Nat.pow_le_pow_right (by decide) (by omega : q+q≤q+l))) cheap
  have small : 3^q ≤ 2^l*(2^(r-j)*t) := by
    have hi := Nat.le_of_dvd (by omega : 0<2^l*orbit z j+1) dvd
    rw [Nat.pow_add] at hi
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=j) (by decide : 0<3))
    rw [Nat.mul_left_comm,←Nat.mul_assoc _ (2^(r-j)),←shape,Nat.mul_add,Nat.mul_one]
    have := Nat.one_le_pow l 2 (by decide)
    omega
  have short : 2^q<2^(r-j)*t := by
    have both := Nat.lt_of_lt_of_le cheap small
    rw [Nat.add_comm,Nat.pow_add] at both
    exact Nat.lt_of_mul_lt_mul_left both
  refine ⟨?_,q,lq,cheap,Nat.lt_of_lt_of_le short (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le r j)))⟩
  unfold Block raw
  rw [←shape,Nat.add_sub_cancel]
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : j+(l+1)≤j+q)) dvd

/-- All larger shifts are impossible by price and size. -/
theorem boundShift {l q r t : Nat} (size : t≤3^(15*r))
    (cheap : 2^(q+l)<3^q) (short : 2^q<2^r*t) : l<15*r := by
  have tight : 2^q < 2^(25*r) := by
    have hi := Nat.pow_le_pow_left (by decide : 2*3^15≤2^25) r
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hi
    exact Nat.lt_of_lt_of_le short (Nat.le_trans (Nat.mul_le_mul_left _ size) hi)
  have qlt : q≤25*r := by
    exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h)) tight
  have lim : 3^(25*r) ≤ 2^(25*r+15*r) := by
    rw [←Nat.add_mul,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) r
  apply Nat.lt_of_not_ge
  intro long
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le qlt
  rw [e,Nat.pow_add 3 q] at lim
  have strong : 2^(q+l)*2^k < 3^q*3^k :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right cheap (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  rw [←Nat.pow_add] at strong
  exact Nat.not_lt_of_ge (Nat.le_trans lim (Nat.pow_le_pow_right (by decide) (by omega))) strong
end Incoming
