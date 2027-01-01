import K2Period
namespace K2Period
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1500000
def exp (z : Nat) := m0+L*z-5335
def quotient (z : Nat) := 2^exp z/M
theorem book (z : Nat) : 2^exp z = r+M*quotient z := by
 have hs : exp z = m0-5335+L*z := by
   have h : m0≥5335 := by decide +kernel
   unfold exp
   omega
 have h : 2^exp z%M=r := by
   rw [hs,Nat.pow_add,Nat.pow_mul,Nat.mul_mod,initial, Nat.pow_mod (2^L),stride,Nat.one_pow]
   have h1 : 1%M=1 := by decide +kernel
   rw [h1,Nat.mul_one,Nat.mod_eq_of_lt (by decide +kernel : r<M)]
 unfold quotient
 exact (Nat.mod_add_div (2^exp z) M).symm.trans (by rw [h])
def Q : Nat := 2^64*27
structure Row where
 d : Nat
 shift : Nat
 plus : Nat
 minus : Nat
 residue : Nat
def Row.num (s : Row) (z : Nat) := 2^(exp z+s.shift)+s.plus
def Row.j (s : Row) (z : Nat) := (s.num z-s.minus-2*3^s.d)/(3*3^s.d)
def Row.ok (s : Row) (a b : Nat) :=
 r*2^s.shift+s.plus=(3*s.residue+2)*3^s.d+s.minus+(3*Q*3^s.d)*a ∧
 M*2^s.shift=(3*Q*3^s.d)*b ∧ s.residue<Q
theorem form (s : Row) (a b : Nat) (ok : s.ok a b) (z : Nat) :
 s.num z = (3*(s.residue+Q*(a+b*quotient z))+2)*3^s.d+s.minus := by
 unfold Row.num
 rw [Nat.pow_add, book,Nat.add_mul,Nat.mul_right_comm M,Nat.add_right_comm,ok.1,ok.2.1]
 rw [Nat.mul_add Q,Nat.mul_add 3 s.residue,Nat.mul_add 3 (Q*a),
     Nat.add_right_comm (3*s.residue),Nat.add_mul,Nat.add_mul]
 simp only [Nat.add_mul]
 ac_rfl
theorem cert (s : Row) (a b : Nat) (ok : s.ok a b) (z : Nat) :
 s.num z = (3*s.j z+2)*3^s.d+s.minus ∧ s.j z%Q=s.residue := by
 have h := form s a b ok z
 have e : s.j z = s.residue+Q*(a+b*quotient z) := by
   unfold Row.j
   rw [h,Nat.add_sub_cancel,Nat.add_mul,Nat.add_sub_cancel,Nat.mul_right_comm 3,
       Nat.mul_div_cancel_left _ (by exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))]
 rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ok.2.2]
 exact ⟨h,rfl⟩
end K2Period
