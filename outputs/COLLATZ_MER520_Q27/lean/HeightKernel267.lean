import PowerData261
import Mathlib.Data.Nat.ModEq

namespace Height267
open TerrasClock (orbit shortcut)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 700

/-- Exact valuation, expressed without a convention at zero. -/
def Exact (h v : Nat) : Prop := 2^h ∣ v ∧ ¬ 2^(h+1) ∣ v

theorem exactMod (h v : Nat) : Exact h v ↔ v%2^(h+1)=2^h := by
  constructor
  · rintro ⟨⟨u,rfl⟩,no⟩
    rw [Nat.pow_succ] at no ⊢
    have hu : ¬2 ∣ u := fun h => no (Nat.mul_dvd_mul_left _ h)
    rw [Nat.mul_mod_mul_left,show u%2=1 by omega,Nat.mul_one]
  · intro hm
    have eq := Nat.mod_add_div v (2^(h+1))
    rw [hm,Nat.pow_succ, Nat.mul_assoc] at eq
    refine ⟨⟨1+2*(v/(2^h*2)),?_⟩,fun hd => ?_⟩
    · rw [Nat.mul_add,Nat.mul_one]
      exact eq.symm
    · have hpos : 0<2^h := Nat.pow_pos (by decide)
      exact hpos.ne' (hm.symm.trans (Nat.mod_eq_zero_of_dvd hd))

theorem exactUnique {p q v : Nat} (a : Exact p v) (b : Exact q v) : p=q := by
  rcases Nat.lt_trichotomy p q with lt|eq|gt
  · exact False.elim (a.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 lt) b.1))
  · exact eq
  · exact False.elim (b.2 (Nat.dvd_trans (Nat.pow_dvd_pow 2 gt) a.1))

/-- Solve c*u+a = 0 modulo powers of 2, using one binary digit at each step. -/
def root (a c : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let u := root a c k
    if ((a+c*u)/2^k)%2=0 then u else u+2^k

theorem rootSpec (a c : Nat) (odd : c%2=1) (k : Nat) :
    root a c k < 2^k ∧ 2^k ∣ a+c*root a c k := by
  induction k with
  | zero => exact ⟨by rw [root]; decide, Nat.one_dvd _⟩
  | succ k ih =>
    obtain ⟨small,v,eq⟩ := ih
    rw [root]
    rw [eq,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2)),Nat.pow_succ]
    split
    · exact ⟨by omega, v/2, by rw [eq,Nat.mul_assoc,show 2*(v/2)=v by omega]⟩
    · refine ⟨by omega,(v+c)/2,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,eq,Nat.mul_comm c (2^k),←Nat.mul_add,Nat.mul_assoc,
          show 2*((v+c)/2)=v+c by omega]

/-- At height 180+d the modulus on the free parameter is 2^(d+1). -/
def offset (base d : Nat) := root (base+2^d) (3^292) (d+1)

theorem offsetSpec (base d : Nat) :
    offset base d < 2^(d+1) ∧ (base+3^292*offset base d)%2^(d+1)=2^d := by
  obtain ⟨lo,dv⟩ := rootSpec (base+2^d) (3^292) (by decide +kernel) (d+1)
  refine ⟨lo,?_⟩
  change 2^(d+1) ∣ base+2^d+3^292*offset base d at dv
  rw [Nat.add_right_comm] at dv
  have zero : 2^(d+1) ∣ 2^d+2^d := by rw [←Nat.mul_two,←Nat.pow_succ]
  have eq := Nat.ModEq.add_right_cancel' (2^d) (dv.modEq_zero_nat.trans zero.modEq_zero_nat.symm)
  exact (show (base+3^292*offset base d)%2^(d+1)=2^d%2^(d+1) from eq).trans
    (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))

theorem crt (base d r : Nat) :
    Exact (180+d) (2^180*(base+3^292*r)) ↔ r%2^(d+1)=offset base d := by
  rw [exactMod, Nat.add_assoc 180 d 1,Nat.pow_add 2 180 (d+1),
    Nat.mul_mod_mul_left,Nat.pow_add 2 180 d]
  obtain ⟨lo,eq⟩ := offsetSpec base d
  constructor
  · intro h
    have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) h
    have hh : Nat.ModEq (2^(d+1)) (base+3^292*r) (base+3^292*offset base d) :=
      he.trans eq.symm
    have co : Nat.Coprime (2^(d+1)) (3^292) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have cc := Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_left_cancel' base hh)
    exact (show r%2^(d+1)=offset base d%2^(d+1) from cc).trans (Nat.mod_eq_of_lt lo)
  · intro h
    apply congrArg (fun z => 2^180*z)
    have cc : Nat.ModEq (2^(d+1)) r (offset base d) := h.trans (Nat.mod_eq_of_lt lo).symm
    exact Eq.trans (cc.mul_left (3^292) |>.add_left base) eq

theorem unitOrbit {y : Nat} (unit : y%3 ≠ 0) (k : Nat) : orbit y k%3 ≠ 0 := by
  induction k with
  | zero => exact unit
  | succ k ih =>
    rw [orbit]
    by_cases h : orbit y k%2=1
    · have e := TerrasClock.shortcut_odd h
      omega
    · have e := TerrasClock.shortcut_even (show orbit y k%2=0 by omega)
      omega

/-- One lifted ternary digit is enough. The final module supplies this lemma. -/
def Digit : Prop := ∀ d u : Nat, ∃ l z : Nat, 2^l=1+3^(d+1)*z ∧ (u+z)%3=0

theorem powersFromDigit (digit : Digit) {y : Nat} (unit : y%3 ≠ 0) (d L : Nat) :
    ∃ m t : Nat, L<m ∧ L<t ∧ 2^m=y+3^(d+1)*t := by
  induction d generalizing L with
  | zero =>
    let a := y+3*L+1
    have z : 2^(2*a)%3=1 := by
      rw [Nat.pow_mul,Nat.pow_mod,show 2^2%3=1 by decide,Nat.one_pow]
    obtain ⟨m,large,md⟩ : ∃ m : Nat, a≤m ∧ 2^m%3=y%3 := by
      by_cases h : y%3=1
      · exact ⟨2*a,by omega,z.trans h.symm⟩
      · exact ⟨2*a+1,by omega,by rw [Nat.pow_succ,Nat.mul_mod,z]; omega⟩
    have grow : m<2^m := Nat.lt_two_pow_self
    unfold a at large
    refine ⟨m,(2^m-y)/3,by omega,by omega,?_⟩
    rw [Nat.pow_one]
    omega
  | succ d ih =>
    obtain ⟨m,u,hm,hu,eq⟩ := ih (3*L+2)
    have md : 2^m%3=y%3 := by
      rw [eq,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    obtain ⟨l,z,hz,ok⟩ : ∃ l z : Nat, 2^l=1+3^(d+1)*z ∧ (u+2^m*z)%3=0 := by
      by_cases h : 2^m%3=1
      · obtain ⟨l,z,p,e⟩ := digit d u
        exact ⟨l,z,p,by rw [Nat.add_mod,Nat.mul_mod,h,Nat.one_mul];omega⟩
      · obtain ⟨l,z,p,e⟩ := digit d (2*u)
        exact ⟨l,z,p,by rw [Nat.add_mod,Nat.mul_mod,show 2^m%3=2 by omega];omega⟩
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero ok
    refine ⟨m+l,t,by omega,by omega,?_⟩
    rw [Nat.pow_add,hz,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (2^m) (3^(d+1)),
        Nat.pow_succ 3 (d+1),Nat.mul_assoc,←ht,Nat.mul_add,←Nat.add_assoc,←eq]

end Height267
