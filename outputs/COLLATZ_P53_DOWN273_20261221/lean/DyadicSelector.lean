import Lean

namespace DyadicSelector

private theorem lowOrHigh {x m : Nat} (hm : 0<m) (hx : x<2*m) :
    x=x%m ∨ x=x%m+m := by
  have b : x/m<2 := (Nat.div_lt_iff_lt_mul hm).2 hx
  have e := Nat.mod_add_div x m
  have h : x/m=0 ∨ x/m=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ b)
  rcases h with z|o
  · rw [z,Nat.mul_zero,Nat.add_zero] at e
    exact Or.inl e.symm
  · rw [o,Nat.mul_one] at e
    exact Or.inr e.symm

private theorem toggle (a b m : Nat) (hm : 0<m) (h : a%m=b%m) :
    a%(2*m)=b%(2*m) ∨ (a+m)%(2*m)=b%(2*m) := by
  let x := a%(2*m)
  let y := b%(2*m)
  have hM : 0<2*m := by omega
  have hD : m ∣ 2*m := ⟨2,Nat.mul_comm _ _⟩
  have hx : x<2*m := Nat.mod_lt _ hM
  have hy : y<2*m := Nat.mod_lt _ hM
  have hxy : x%m=y%m := by
    unfold x y
    rw [Nat.mod_mod_of_dvd _ hD,Nat.mod_mod_of_dvd _ hD]
    exact h
  rcases lowOrHigh hm hx with lx|ux <;> rcases lowOrHigh hm hy with ly|uy
  · exact Or.inl (by change x=y; omega)
  · apply Or.inr
    have e : x+m=y := by omega
    have z := Nat.add_mod_eq_add_mod_right m (show a%(2*m)=x%(2*m) by
      change x=x%(2*m); exact (Nat.mod_eq_of_lt hx).symm)
    rw [z,e,Nat.mod_eq_of_lt hy]
  · apply Or.inr
    have e : x+m=y+2*m := by omega
    have z := Nat.add_mod_eq_add_mod_right m (show a%(2*m)=x%(2*m) by
      change x=x%(2*m); exact (Nat.mod_eq_of_lt hx).symm)
    rw [z,e,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
  · exact Or.inl (by change x=y; omega)

/-- An affine map with odd slope hits each residue modulo a power of two,
  and its dyadic lift can retain an already selected lower residue. -/
theorem existsAffine (A B T k : Nat) (odd : B%2=1) :
    ∃ t, t<2^k ∧ (A+B*t)%(2^k)=T%(2^k) := by
  induction k with
  | zero => exact ⟨0,by decide,by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := ih
    let m := (2:Nat)^k
    have hm : 0<m := Nat.pow_pos (by decide)
    have e : 2^(k+1)=2*m := by rw [Nat.pow_succ]; unfold m; ac_rfl
    rw [e]
    rcases toggle (A+B*t) T m hm he with lo|hi
    · exact ⟨t,by change t<m at ht; omega,lo⟩
    · refine ⟨t+m,by change t<m at ht; omega,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc]
      have hB : (B*m)%(2*m)=m%(2*m) := by
        rw [Nat.mul_mod_mul_right,odd,Nat.one_mul,Nat.mod_eq_of_lt (by omega : m<2*m)]
      rw [Nat.add_mod_eq_add_mod_left _ hB]
      exact hi

#print axioms existsAffine
end DyadicSelector
