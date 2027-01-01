import Mer488

namespace Mer489
open TerrasClock Mer481 Mer482 Mer484

-- J counts the extra stages after the first one.
def seq : Nat → Nat → Nat → Bool
  | 0, t => bad t
  | J+1, t => stage t (seq J (78*t/100))

def last : Nat → Nat → Nat
  | 0, t => t
  | J+1, t => last J (78*t/100)

def time : Nat → Nat → Nat
  | 0, t => t
  | J+1, t => t + time J (78*t/100)

theorem last_le (J t : Nat) : last J t ≤ t := by
  induction J generalizing t with
  | zero => exact Nat.le_refl _
  | succ J ih => exact Nat.le_trans (ih (78*t/100)) (by omega)

theorem uniform (J : Nat) {k t h r : Nat} (lo : t≤h) (hi : h≤k+5)
    (budget : 350000*(2^J*r) ≤ last J t) :
    2^r*(band (seq J t) h).length ≤ 3*(k+7)^2*2^h := by
  induction J generalizing t h r with
  | zero =>
    simp only [last,Nat.pow_zero,Nat.one_mul] at budget
    apply Nat.le_trans (dyadic h t r lo (by omega))
    apply Nat.mul_le_mul_right
    have := Nat.pow_pos (show 0<k+7 by omega) (n:=2)
    omega
  | succ J ih =>
    have big := Nat.le_trans budget (last_le (J+1) t)
    have rr := Nat.mul_le_mul_right r (Nat.pow_pos (show 0<2 by decide) (n:=J+1))
    apply Mer488.interval (seq J (78*t/100)) lo hi (by omega)
    intro j lj hj
    apply ih lj hj
    rw [← Nat.mul_assoc (2^J) 2 r,← Nat.pow_succ]
    exact budget

theorem clock (J t : Nat) : 22*time J t ≤ 100*t := by
  induction J generalizing t with
  | zero => rw [time]; omega
  | succ J ih =>
    have := ih (78*t/100)
    rw [time]
    omega

theorem height (J : Nat) {z t : Nat} (pos : 0<z) (lo : t≤z.log2)
    (good : seq J t z=false) :
    0<orbit z (time J t) ∧
    1000*(orbit z (time J t)).log2 + 195*time J t ≤ 1000*z.log2 + 999*(J+1) := by
  induction J generalizing z t with
  | zero =>
    obtain ⟨p,g⟩ := Mer483.next pos lo good
    exact ⟨p,g.2⟩
  | succ J ih =>
    rw [seq,stage,Bool.or_eq_false_iff] at good
    obtain ⟨p,g⟩ := Mer483.next pos lo good.1
    unfold Mer483.Geo at g
    obtain ⟨pp,hh⟩ := ih p (show 78*t/100 ≤ (orbit z t).log2 by omega) good.2
    rw [time,orbit_add]
    exact ⟨pp,by omega⟩

end Mer489
