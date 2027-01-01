import Init

namespace Four

/-- Fixed weights for the listed four sectors and the exterior. -/
def weight (x : Nat) : Nat :=
  if x%32=3 then 17179869184
  else if x%256=199 then 68719476736
  else if x%2048=341 ∨ x%2048=1075 then 4096 else 1

def rank (x : Nat) : Nat := weight x * (2*x+1)

structure Row where
  a : Nat
  d : Nat
  b : Nat
  s : Nat

def stable (b s m r : Nat) : Bool :=
  decide (s%m=0 ∨ b%Nat.gcd s m ≠ r%Nat.gcd s m)

def fixed (b s : Nat) : Bool :=
  stable b s 32 3 && stable b s 256 199 &&
  stable b s 2048 341 && stable b s 2048 1075

def test (e : Row) : Bool :=
  fixed e.a e.d && fixed e.b e.s &&
  decide (4096*rank e.b < 729*rank e.a) &&
  decide (4096*(weight e.b*(2*e.s)) ≤ 729*(weight e.a*(2*e.d)))

/- Euclidean congruence argument from P53ThreeCore. -/
theorem affineAvoid {b s m r t : Nat}
    (h : b%Nat.gcd s m ≠ r%Nat.gcd s m) :
    (b+s*t)%m ≠ r := by
  intro eq
  let g := Nat.gcd s m
  have hm : g ∣ m := Nat.gcd_dvd_right s m
  have hs : g ∣ s := Nat.gcd_dvd_left s m
  have hst : g ∣ s*t := by
    rcases hs with ⟨k,hk⟩
    exact ⟨k*t,by rw [hk]; ac_rfl⟩
  have hz : (s*t)%g=0 := Nat.mod_eq_zero_of_dvd hst
  have hb : (b+s*t)%g=b%g := by
    simp only [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]
  have hmod := Nat.mod_mod_of_dvd (b+s*t) hm
  apply h
  calc
    b%g=(b+s*t)%g := hb.symm
    _ = ((b+s*t)%m)%g := hmod.symm
    _ = r%g := by rw [eq]

theorem eqMod {b s m r : Nat} (h : stable b s m r = true) (t : Nat) :
    ((b+s*t)%m=r ↔ b%m=r) := by
  unfold stable at h
  rcases of_decide_eq_true h with h | h
  · have hs : (s*t)%m=0 := by
      rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
    simp only [Nat.add_mod,hs,Nat.add_zero,Nat.mod_mod]
  · have ha : b%m ≠ r := by simpa using (affineAvoid (t:=0) h)
    exact iff_of_false (affineAvoid h) ha

theorem fixedWeight {b s : Nat} (h : fixed b s = true) (t : Nat) :
    weight (b+s*t) = weight b := by
  simp only [fixed,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨g,f⟩,k⟩,l⟩
  simp only [weight,eqMod g t,eqMod f t,eqMod k t,eqMod l t]

theorem affine {b s : Nat} (h : fixed b s = true) (t : Nat) :
    rank (b+s*t) = rank b + weight b*(2*s)*t := by
  unfold rank
  rw [fixedWeight h, show 2*(b+s*t)+1 = (2*b+1)+2*s*t by
    rw [Nat.mul_assoc 2 s t,Nat.mul_add]; omega, Nat.mul_add, Nat.mul_assoc (weight b) (2*s) t]

theorem descend (e : Row) (h : test e = true) (t : Nat) :
    4096*rank (e.b+e.s*t) < 729*rank (e.a+e.d*t) := by
  simp only [test,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨f,g⟩,c⟩,d⟩
  have ds := Nat.mul_le_mul_right t (of_decide_eq_true d)
  rw [Nat.mul_assoc 4096,Nat.mul_assoc 729] at ds
  rw [affine g, affine f, Nat.mul_add 4096, Nat.mul_add 729]
  exact Nat.add_lt_add_of_lt_of_le (of_decide_eq_true c) ds

end Four
