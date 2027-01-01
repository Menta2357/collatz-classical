import Mer499

namespace Mer500
open TerrasClock Mer498 Mer499

theorem algebra {X Y t u h g f : Nat} (xy : X≤Y) (half : 2*u≤t)
    (room : 96*Y≤t)
    (geo : 64*Y*(g+t) ≤ 64*Y*(h+u+6)+12*t)
    (ih : 2*X*Y*(f+u)+3*X*u ≤ 2*X*Y*g+6*Y*u) :
    2*X*Y*(f+t)+X*t ≤ 2*X*Y*h+3*Y*t := by
  have slack : X*t + 4*(Y*u) ≤ 2*(Y*t) + 2*(X*u) := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le half
    have a := Nat.mul_le_mul_right s xy
    rw [hs,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm X 2,Nat.mul_left_comm Y 2]
    omega
  have cost := Nat.mul_le_mul_left X room
  rw [Nat.mul_left_comm X 96] at cost
  have step := Nat.mul_le_mul_left X geo
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm X 64,
    Nat.mul_left_comm X 12,Nat.mul_comm Y 6,Nat.mul_left_comm X 6] at step
  simp only [Nat.mul_add,Nat.mul_assoc] at ih ⊢
  omega

theorem liftIH {X Y f g u : Nat}
    (ih : 2*X*Y*(f+u)+X*u ≤ 2*X*Y*g+3*Y*u) :
    2*(X*2)*(Y*3)*(f+u)+3*(X*2)*u ≤ 2*(X*2)*(Y*3)*g+6*(Y*3)*u := by
  have a := Nat.mul_le_mul_left 6 ih
  rw [Nat.mul_add,Nat.mul_add 6] at a
  apply Nat.le_trans _ (Nat.le_trans a _)
  · apply Nat.le_of_eq
    rw [show 6=2*3 by decide]
    ac_rfl
  · apply Nat.le_of_eq
    rw [show 6=2*3 by decide]
    ac_rfl

theorem invariant {d t z r : Nat} (hr : 1≤r) (hb : Budget d t r)
    (pos : 0<z) (lo : t≤z.log2) (good : blocks d t z=false) :
    let w := orbit z (time d t)
    0<w ∧ 2*2^d*3^d*(w.log2+t)+2^d*t ≤ 2*2^d*3^d*z.log2+3*3^d*t := by
  induction d generalizing t z r with
  | zero =>
    simp only [time,orbit,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    exact ⟨pos,by omega⟩
  | succ d ih =>
    rw [blocks] at good
    obtain ⟨p,l,_,geo,suffix⟩ := physical (margin_ge _) pos lo good
    obtain ⟨p',tail⟩ := ih (by omega : 1≤8*r) (down hr hb) p l suffix
    rw [time,orbit_add]
    refine ⟨p',?_⟩
    apply algebra (Nat.pow_le_pow_left (by decide) _) (upper (margin_ge _) t).1
      (limits hr hb).2.1 geo
    rw [Nat.pow_succ 2 d,Nat.pow_succ 3 d]
    exact liftIH tail

theorem height {d t z r : Nat} (hr : 1≤r) (hb : Budget d t r)
    (pos : 0<z) (lo : t≤z.log2) (hi : z.log2≤t+5) (good : blocks d t z=false) :
    2*2^d*(orbit z (time d t)).log2 ≤ 2*2^d*5 + 3*t := by
  have g := (invariant hr hb pos lo good).2
  have a := Nat.mul_le_mul_left (2*2^d*3^d) hi
  rw [Nat.mul_add] at a g
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<3) (n:=d))
  rw [Nat.add_mul,Nat.mul_right_comm (2*2^d) _ (3^d),
    Nat.mul_right_comm (2*2^d) 5,Nat.mul_right_comm 3 t]
  omega

end Mer500
