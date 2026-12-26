import ShadowCharge15Barrier

namespace ShadowChargeAlgebra
open TerrasClock P53Balance
set_option maxHeartbeats 1500000

theorem cycles (n : Nat) :
    orbit 1 (2*n)=1 ∧ oddCount 1 (2*n)=n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega, orbit_add, oddCount_add, ih.1, ih.2]
    have o : orbit 1 2=1 := by decide +kernel
    have c : oddCount 1 2=1 := by decide +kernel
    rw [o,c]
    exact ⟨rfl,rfl⟩

theorem extendHit {x k : Nat} (h : orbit x k=1) (n : Nat) :
    orbit x (k+2*n)=1 ∧ oddCount x (k+2*n)=oddCount x k+n := by
  rw [orbit_add,oddCount_add,h,(cycles n).1,(cycles n).2]
  exact ⟨rfl,rfl⟩

theorem balanceExponents {A B C D : Nat} (h : A+2*B=C+2*D) :
    ∃ m n : Nat, A+2*m=C+2*n ∧ B+n=D+m := by
  by_cases e : D≤B
  · exact ⟨B-D,0,by omega,by omega⟩
  · exact ⟨0,D-B,by omega,by omega⟩

/-- Two arbitrary positive 2/3-smooth slopes (with common factor f)
    can be made exactly compatible by adding physical 1→2→1 cycles,
    provided their cross coefficient grades agree at known hits to 1.
    This is existence of a Link at the base, not uniform parity
    or coverage of all parameters. -/
theorem linkFromGrade {x y k l a b c d f : Nat}
    (hx : orbit x k=1) (hy : orbit y l=1)
    (grade : l+a+2*(oddCount x k+b)=k+c+2*(oddCount y l+d)) :
    Link x (2^a*3^b*f) y (2^c*3^d*f) := by
  obtain ⟨m,n,e2,e3⟩ := balanceExponents grade
  have H := extendHit hx n
  have J := extendHit hy m
  refine ⟨k+2*n,l+2*m,H.1.trans J.1.symm,?_⟩
  rw [H.2,J.2]
  calc
    _ = 2^(l+a+2*m)*3^(oddCount x k+b+n)*f := by
          simp only [Nat.pow_add]; ac_rfl
    _ = 2^(k+c+2*n)*3^(oddCount y l+d+m)*f := by rw [e2,e3]
    _ = _ := by simp only [Nat.pow_add]; ac_rfl

/-- Constructive smallness bound by the binomial first two terms. -/
theorem shrink (n : Nat) : (n+3)*3^n≤3*4^n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have H : (n+1+3)*3≤4*(n+3) := by omega
    calc
      (n+1+3)*3^(n+1) = ((n+1+3)*3)*3^n := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (4*(n+3))*3^n := Nat.mul_le_mul_right _ H
      _ = 4*((n+3)*3^n) := by ac_rfl
      _ ≤ 4*(3*4^n) := Nat.mul_le_mul_left _ ih
      _ = 3*4^(n+1) := by rw [Nat.pow_succ]; ac_rfl

theorem arbitrarilySmall (A B : Nat) (hb : 0<B) :
    ∃ n : Nat, A*3^n < B*4^n := by
  let n := 3*A
  have H := shrink n
  have h : 3*A<n+3 := by unfold n; omega
  have g : (3*A)*3^n < (n+3)*3^n :=
    Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))
  have L : 3*(A*3^n)<3*4^n := by
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le g H
  have lt : A*3^n<4^n := by omega
  have p : 4^n≤B*4^n := by
    have v := Nat.mul_le_mul_right (4^n) (show 1≤B by omega)
    simpa using v
  exact ⟨n,Nat.lt_of_lt_of_le lt p⟩
end ShadowChargeAlgebra
