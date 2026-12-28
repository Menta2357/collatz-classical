import Lean
namespace MinYRecLift3
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩:=ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega]
      exact hv
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]
theorem lift (A B S n : Nat) (AS : A%3=S%3) (B0 : B%3=0) (odd : (B/3)%2=1) :
    ∃ u q : Nat, ∀ w : Nat, A+B*(u+2^n*w)=S+3*(2^n*(q+(B/3)*w)) := by
  obtain ⟨u,q,E⟩:=solve (A/3) (B/3) (S/3) n odd
  have B1 : B=3*(B/3) := by omega
  have L : A+B*u=S+3*(2^n*q) := by
    have H := congrArg (fun x : Nat=>3*x) E
    simp only [Nat.mul_add] at H
    rw [←Nat.mul_assoc 3 (B/3) u,←B1] at H
    omega
  refine ⟨u,q,fun w => ?_⟩
  have R : B*(2^n*w)=3*(2^n*((B/3)*w)) := by
    calc
      _ = (3*(B/3))*(2^n*w) := congrArg (fun x=>x*(2^n*w)) B1
      _ = _ := by ac_rfl
  rw [Nat.mul_add,←Nat.add_assoc,L,R]
  simp only [Nat.mul_add,Nat.add_assoc]
end MinYRecLift3
