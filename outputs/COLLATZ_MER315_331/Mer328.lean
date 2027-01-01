import Mer327

namespace Mer328

theorem jump (r : Nat) :
    ∃ t : Nat, t%3=1 ∧ 2^(2*3^r)=1+3^(r+1)*t := by
  induction r with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨t,h,e⟩ := ih
    refine ⟨t+3^(r+1)*t^2+3^(2*r+1)*t^3,?_,?_⟩
    · rw [pow_succ 3 r,pow_succ 3 (2*r)]
      simp [Nat.add_mod,Nat.mul_mod,h]
    · rw [pow_succ 3 r,←Nat.mul_assoc 2,pow_mul 2,e]
      rw [show 2*r+1=r+r+1 by omega,pow_succ 3 (r+r),pow_add 3 r r]
      ring

theorem digit (u w z : Nat) (hw : w%3≠0) :
    u%3=0 ∨ (u+w)%3=0 ∨ (u+2*w+3*z)%3=0 := by
  simp [Nat.add_mod,Nat.mul_mod]
  rcases (show w%3=1 ∨ w%3=2 by omega) with e|e <;>
    rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with f|f|f <;> simp [e,f]

theorem start (x b D : Nat) (hx : x%3≠0) :
    ∃ d : Nat, D≤d ∧ b≤2^d*x := by
  refine ⟨D+b,by omega,?_⟩
  have t := Nat.lt_two_pow_self (n:=D+b)
  exact (show b≤2^(D+b) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem unitPow (x d : Nat) (hx : x%3≠0) : (2^d*x)%3≠0 := by
  induction d with
  | zero => simpa using hx
  | succ d ih =>
    rw [show 2^(d+1)*x=2*(2^d*x) by rw [pow_succ]; ring,Nat.mul_mod]
    rcases (show (2^d*x)%3=1 ∨ (2^d*x)%3=2 by omega) with f|f <;> rw [f] <;> decide

theorem first (x b D : Nat) (hx : x%3≠0) (hb : b%3≠0) :
    ∃ d u : Nat, D≤d ∧ b+3*u=2^d*x := by
  obtain ⟨d,h,l⟩ := start x b D hx
  have un := unitPow x d hx
  by_cases e : (2^d*x)%3=b%3
  · exact ⟨d,(2^d*x-b)/3,h,by omega⟩
  · refine ⟨d+1,(2*(2^d*x)-b)/3,by omega,?_⟩
    rw [show 2^(d+1)*x=2*(2^d*x) by rw [pow_succ]; ring]
    have g : (2*(2^d*x))%3=b%3 := by
      rw [Nat.mul_mod]
      rcases (show (2^d*x)%3=1 ∨ (2^d*x)%3=2 by omega) with f|f <;> rw [f] <;> omega
    omega

theorem liftDigit (r b d u x : Nat) (hb : b%3≠0)
    (e : b+3^(r+1)*u=2^d*x) :
    ∃ f v : Nat, d≤f ∧ b+3^(r+2)*v=2^f*x := by
  obtain ⟨t,ht,eq⟩ := jump r
  let y := 2^d*x
  let m := 2*3^r
  have hy : y%3=b%3 := by
    unfold y
    rw [←e,pow_succ]
    simp [Nat.add_mod,Nat.mul_mod]
  have hw : (t*y)%3≠0 := by rw [Nat.mul_mod,ht,hy,one_mul,Nat.mod_mod]; exact hb
  have pay (f c : Nat) (le : d≤f) (hc : c%3=0)
      (g : b+3^(r+1)*c=2^f*x) :
      ∃ f v : Nat, d≤f ∧ b+3^(r+2)*v=2^f*x := by
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero hc
    exact ⟨f,v,le,by rw [pow_succ 3 (r+1),Nat.mul_assoc,←hv,g]⟩
  rcases digit u (t*y) (3^r*t^2*y) hw with h|h|h
  · exact pay d u le_rfl h e
  · apply pay (d+m) _ (by omega) h
    rw [pow_add 2 d,show 2^m=1+3^(r+1)*t from eq,Nat.mul_add (3^(r+1)),←Nat.add_assoc,e]
    unfold y
    ring
  · apply pay (d+m*2) _ (by omega) h
    rw [pow_add 2 d,pow_mul 2 m,show 2^m=1+3^(r+1)*t from eq,
        Nat.add_assoc u,Nat.mul_add (3^(r+1)),←Nat.add_assoc,e]
    unfold y
    rw [pow_succ 3 r]
    ring

theorem direct (p b x D : Nat) (hx : x%3≠0) (hb : 0<p → b%3≠0) :
    ∃ d u : Nat, D≤d ∧ b+3^p*u=2^d*x := by
  cases p with
  | zero =>
    obtain ⟨d,h,l⟩ := start x b D hx
    exact ⟨d,2^d*x-b,h,by simp [Nat.add_sub_of_le l]⟩
  | succ r =>
    have ub := hb (by omega)
    clear hb
    induction r with
    | zero => simpa using first x b D hx ub
    | succ r ih =>
      obtain ⟨d,u,h,e⟩ := ih
      obtain ⟨f,v,l,g⟩ := liftDigit r b d u x ub e
      exact ⟨f,v,h.trans l,g⟩

end Mer328
