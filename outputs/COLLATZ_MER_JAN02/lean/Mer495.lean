import Mer494

namespace Mer495

def p (M : Nat) := (3^M).log2
def D (M : Nat) := 2*M^2
def A (M : Nat) := (M-2)*p M
def U (M : Nat) := (M+2)*(p M+1)
def next (M t : Nat) := A M*t/D M

theorem logs (M : Nat) : 11*M < 7*(p M+1) ∧ 29*p M ≤ 46*M := by
  constructor
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.pow_mul,Nat.mul_comm 7,Nat.pow_mul]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2^11≤3^7) M)
    rw [← Nat.pow_mul,Nat.mul_comm 7,Nat.pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_log2_self (by decide)
  · apply Nat.le_of_not_gt
    intro g
    apply Nat.not_lt_of_ge _ (Nat.pow_lt_pow_right (by decide : 1<2) g)
    change 2^(29*p M) ≤ 2^(46*M)
    rw [Nat.mul_comm 29,Nat.pow_mul,Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left
      (Nat.log2_self_le (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<3) (n:=M)))) 29)
    rw [← Nat.pow_mul,Nat.mul_comm M,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _

theorem constants {M : Nat} (hm : 64≤M) :
    3*D M ≤ 4*A M ∧ 29*A M ≤ 23*D M ∧ A M ≤ U M ∧
    8*U M ≤ 7*D M ∧ M*(U M-A M) ≤ 4*D M := by
  obtain ⟨l,u⟩ := logs M
  have m := Nat.mul_le_mul_right M hm
  have lo := Nat.mul_le_mul_right M (show 11*M ≤ 7*p M+6 by omega)
  have hi := Nat.mul_le_mul_right M u
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (p M) M] at lo
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (p M) M] at hi
  have a : A M + 2*p M = M*p M := by
    unfold A
    rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 2≤M)]
  have c : U M = A M + (4*p M+M+2) := by
    unfold U
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  have diff : M*(U M-A M) = 4*(M*p M)+M*M+2*M := by
    rw [c,Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_add,
      Nat.mul_left_comm M 4,Nat.mul_comm M 2]
  unfold D
  rw [Nat.pow_two]
  omega

theorem cube : 2*23^3 ≤ 29^3 := by decide

theorem positive {M : Nat} (hm : 64≤M) : 0<D M :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by omega))

theorem lengths {M : Nat} (hm : 64≤M) (t : Nat) :
    3*t/4 ≤ next M t ∧ 29*next M t ≤ 23*t := by
  obtain ⟨lo,hi,_⟩ := constants hm
  have pos := positive hm
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<4)
    calc
      _ = (3*t/4*4)*D M := by ac_rfl
      _ ≤ 3*t*D M := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = 3*D M*t := by ac_rfl
      _ ≤ 4*A M*t := Nat.mul_le_mul_right _ lo
      _ = _ := Nat.mul_assoc ..
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 29 (Nat.div_mul_le_self (A M*t) (D M)))
    rw [← Nat.mul_assoc,Nat.mul_right_comm 23]
    exact Nat.mul_le_mul_right _ hi

theorem three {M : Nat} (hm : 64≤M) (t : Nat) :
    2*next M (next M (next M t)) ≤ t := by
  have a := (lengths hm t).2
  have b := (lengths hm (next M t)).2
  have c := (lengths hm (next M (next M t))).2
  omega

end Mer495
