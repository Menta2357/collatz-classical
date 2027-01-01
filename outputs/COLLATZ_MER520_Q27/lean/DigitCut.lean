import IncomingBase

namespace Incoming
set_option maxHeartbeats 2200000

def raw (r j l t : Nat) : Nat := 2^l * (3^j * 2^(r-j) * t - 1) + 1
def Block (r j l t : Nat) : Prop := 3^(j+(l+1)) ∣ raw r j l t

theorem unitTwo (a : Nat) : 2^a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ,Nat.mul_mod];omega

theorem rawEq (r j l t : Nat) (tp : 0<t) :
    raw r j l t + (2^l-1) = 3^j * (2^(l+(r-j))*t) := by
  have lp : 0<2^l := Nat.pow_pos (by decide)
  have size : 0<3^j*2^(r-j)*t :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) tp
  have aux := congrArg (fun x => 2^l*x) (Nat.sub_add_cancel size)
  change 2^l*(3^j*2^(r-j)*t-1+1)=2^l*(3^j*2^(r-j)*t) at aux
  rw [Nat.mul_add,Nat.mul_one] at aux
  unfold raw
  rw [Nat.pow_add,show 3^j*(2^l*2^(r-j)*t)=2^l*(3^j*2^(r-j)*t) by ac_rfl]
  omega

theorem rawAdd (r j l t b : Nat) (tp : 0<t) :
    raw r j l (t+b)=raw r j l t+3^j*(2^(l+(r-j))*b) := by
  have ht := rawEq r j l t tp
  have ht' := rawEq r j l (t+b) (by omega)
  rw [Nat.mul_add,Nat.mul_add] at ht'
  omega

/-- All competing cuts on an odd run for a given l have the very
    same j: it is the exact ternary valuation of 2^l-1. -/
theorem sharp {r j l t : Nat} (unit : t%3≠0) (blk : Block r j l t) :
    3^j ∣ 2^l-1 ∧ ¬3^(j+1) ∣ 2^l-1 := by
  have eq := rawEq r j l t (by omega)
  have lo : 3^j ∣ raw r j l t :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : j≤j+(l+1))) blk
  refine ⟨(Nat.dvd_add_iff_right lo).mpr (by rw [eq]; exact Nat.dvd_mul_right _ _),?_⟩
  intro hi
  have x : 3^(j+1) ∣ raw r j l t :=
    Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : j+1≤j+(l+1))) blk
  have bad := (Nat.dvd_add_iff_right x).mp hi
  rw [eq,Nat.pow_succ] at bad
  have small := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<3)) bad)
  rw [Nat.mul_mod] at small
  have h := unitTwo (l+(r-j))
  rcases (show t%3=1 ∨ t%3=2 by omega) with hz|hz <;> rw [hz] at small <;> omega

theorem uniqueCut {r j k l t u : Nat} (ht : t%3≠0) (hu : u%3≠0)
    (a : Block r j l t) (b : Block r k l u) : j=k := by
  obtain ⟨lo,hi⟩ := sharp ht a
  obtain ⟨lo',hi'⟩ := sharp hu b
  rcases Nat.lt_trichotomy j k with lt|eq|gt
  · exact False.elim (hi (Nat.dvd_trans (Nat.pow_dvd_pow 3 lt) lo'))
  · exact eq
  · exact False.elim (hi' (Nat.dvd_trans (Nat.pow_dvd_pow 3 gt) lo))

theorem belowDigit {r j l t n : Nat} (tp : 0<t) (lt : l<n)
    (h : Block r j l (t+3^n)) : Block r j l t := by
  unfold Block at h ⊢
  rw [rawAdd r j l t _ tp] at h
  have dvd : 3^(j+(l+1)) ∣ 3^j * (2^(l+(r-j))*3^n) := by
    rw [Nat.mul_left_comm,←Nat.pow_add]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 3 (by omega)) _
  exact (Nat.dvd_add_iff_left dvd).mpr h

theorem avoidDigit {r j l t : Nat} (tp : 0<t) (bad : Block r j l t) :
    ¬Block r j l (t+3^l) := by
  intro other
  unfold Block at other
  rw [rawAdd r j l t _ tp] at other
  have h := (Nat.dvd_add_iff_right (show 3^(j+(l+1)) ∣ raw r j l t from bad)).mpr other
  rw [show j+(l+1)=j+l+1 by omega,Nat.pow_succ 3 (j+l),
    show 3^j*(2^(l+(r-j))*3^l)=3^(j+l)*2^(l+(r-j)) by rw [Nat.pow_add 3];ac_rfl] at h
  exact unitTwo _ (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<3)) h))
end Incoming
