import Std
namespace R370Direct64Classes

/-- Exact order, expressed without a logarithm or a valuation convention at zero. -/
def Exact (e x : Nat) : Prop := 2^e ∣ x ∧ ¬2^(e+1) ∣ x

theorem unique {e f x : Nat} (a : Exact e x) (b : Exact f x) : e=f := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    exact b.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : f+1≤e)) a.1)
  · apply Nat.le_of_not_gt
    intro h
    exact a.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : e+1≤f)) b.1)

theorem oddCancel (e d x : Nat) (odd : d%2=1) :
    2^e ∣ d*x ↔ 2^e ∣ x := by
  have g : Nat.gcd 2 d=1 := by rw [Nat.gcd_rec,odd]; simp
  rw [←Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_pow_left_of_gcd_eq_one g, Nat.one_mul]

theorem oddScale (e d x : Nat) (odd : d%2=1) :
    Exact e (d*x) ↔ Exact e x := by
  unfold Exact
  rw [oddCancel _ d x odd,oddCancel _ d x odd]

theorem shift (a e x : Nat) : Exact (a+e) (2^a*x) ↔ Exact e x := by
  unfold Exact
  rw [Nat.add_assoc a e 1,Nat.pow_add,Nat.pow_add,
    Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide)),
    Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))]

theorem half (e x : Nat) : Exact e x ↔ 2^(e+1) ∣ x+2^e := by
  have h : 2^e ∣ x+2^e ↔ 2^e ∣ x := Nat.dvd_add_left (Nat.dvd_refl _)
  have imp : 2^(e+1) ∣ x+2^e → 2^e ∣ x :=
    fun a => h.mp (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ e)) a)
  by_cases dv : 2^e ∣ x
  · obtain ⟨q,rfl⟩ := dv
    have eq : 2^e*q+2^e=2^e*(q+1) := by rw [Nat.mul_succ]
    have p : 0<2^e := Nat.pow_pos (by decide)
    unfold Exact
    rw [eq,Nat.pow_succ,Nat.mul_dvd_mul_iff_left p,Nat.mul_dvd_mul_iff_left p]
    exact ⟨fun h => by have := h.2; omega,fun h => ⟨Nat.dvd_mul_right _ _,by omega⟩⟩
  · exact ⟨fun h => (dv h.1).elim,fun h => (dv (imp h)).elim⟩

private theorem eqModLE (a d e x y : Nat) (odd : d%2=1)
    (hx : 2^e ∣ a+d*x) (hy : 2^e ∣ a+d*y) (le : x≤y) : y%2^e=x%2^e := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.mul_add,←Nat.add_assoc,Nat.dvd_add_right hx,oddCancel e d v odd] at hy
  obtain ⟨u,rfl⟩ := hy
  rw [Nat.add_mul_mod_self_left]

theorem divClass (a d e r : Nat) (odd : d%2=1) (hr : 2^e ∣ a+d*r)
    (x : Nat) : 2^e ∣ a+d*x ↔ x%2^e=r%2^e := by
  constructor
  · intro hx
    rcases Nat.le_total r x with le|le
    · exact eqModLE a d e r x odd hr hx le
    · exact (eqModLE a d e x r odd hx hr le).symm
  · intro eq
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod d x,eq,
      ←Nat.mul_mod d r,←Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hr

private theorem liftZero (a d e : Nat) (odd : d%2=1) :
    ∃ r, r<2^e ∧ 2^e ∣ a+d*r := by
  induction e with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ e ih =>
    obtain ⟨r,lt,q,hq⟩ := ih
    rw [Nat.pow_succ]
    have p : 0<2^e := Nat.pow_pos (by decide)
    by_cases h : 2 ∣ q
    · exact ⟨r,by omega,by rw [hq,Nat.mul_dvd_mul_iff_left p]; exact h⟩
    · refine ⟨r+2^e,by omega,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,hq,Nat.mul_comm d (2^e),←Nat.mul_add,
        Nat.mul_dvd_mul_iff_left p]
      omega

theorem exactClass (a d e r x : Nat) (odd : d%2=1) (hr : Exact e (a+d*r)) :
    Exact e (a+d*x) ↔ x%2^(e+1)=r%2^(e+1) := by
  rw [half, Nat.add_right_comm]
  rw [half, Nat.add_right_comm] at hr
  exact divClass _ _ _ _ odd hr x

theorem oneClass (a d e : Nat) (odd : d%2=1) :
    ∃ r, r<2^(e+1) ∧ ∀ x, Exact e (a+d*x) ↔ x%2^(e+1)=r := by
  obtain ⟨r,lt,dv⟩ := liftZero (a+2^e) d (e+1) odd
  refine ⟨r,lt,fun x => ?_⟩
  rw [half,Nat.add_right_comm,divClass _ _ _ _ odd dv,Nat.mod_eq_of_lt lt]

end R370Direct64Classes
