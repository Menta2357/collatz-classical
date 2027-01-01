import DigitCut
namespace Incoming
set_option maxHeartbeats 2300000

def Clear (r n t : Nat) := ∀ l, l<n → ∀ j, ¬Block r j l t
def Initial (c : Nat) := c=1 ∨ c=2 ∨ c=4 ∨ c=7 ∨ c=8

theorem sixEven (s : Nat) : 2^(6*s)%9=1 := by
  rw [Nat.pow_mul,Nat.pow_mod,show 2^6%9=1 by decide,Nat.one_pow]

theorem start {r t : Nat} (h : 2^r%9=1) (good : Initial t) : Clear r 2 t := by
  have allowed : t%3≠0 ∧ 0<t ∧ t<9 ∧ (2*t)%9≠1 := by unfold Initial at good;omega
  intro l lt j bad
  obtain ⟨lo,hi⟩ := sharp allowed.1 bad
  rcases (show l=0 ∨ l=1 by omega) with hz|hz
  · rw [hz] at hi
    exact hi (Nat.dvd_zero _)
  subst l
  have k : j=0 := by
    have le := Nat.le_of_dvd (by decide : 0<2^1-1) lo
    by_cases hz : 0<j
    · have := Nat.pow_le_pow_right (by decide : 0<3) hz;omega
    omega
  subst j
  have hit := Nat.mod_eq_zero_of_dvd bad
  have eq := rawEq r 0 1 t allowed.2.1
  rw [Nat.sub_zero,Nat.pow_zero,Nat.one_mul,Nat.pow_add] at eq
  have rem := congrArg (fun x : Nat => x%9) eq
  change (raw r 0 1 t + 1)%9 = (2^1*2^r*t)%9 at rem
  change raw r 0 1 t % 9=0 at hit
  rw [Nat.mul_mod (2^1*2^r),Nat.mul_mod (2^1),h,show 2^1%9*1%9=2 by decide,
      Nat.mod_eq_of_lt allowed.2.2.1] at rem
  omega

theorem chooseNext {r n t : Nat} (unit : t%3≠0) (n2 : 2≤n) (size : t<3^n)
    (past : Clear r n t) :
    ∃ u, u%9=t%9 ∧ u<3^(n+1) ∧ Clear r (n+1) u := by
  have rem : (t+3^n)%9=t%9 := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le n2
    rw [eq,Nat.pow_add 3 2,show 3^2=9 by decide];omega
  by_cases bad : ∃ j, Block r j n t
  · obtain ⟨j,hj⟩ := bad
    refine ⟨t+3^n,rem,by rw [Nat.pow_succ];omega,?_⟩
    intro l lt k hk
    by_cases le : l<n
    · exact past l le k (belowDigit (by omega) le hk)
    rw [show l=n by omega] at hk
    have uk : (t+3^n)%3≠0 := by omega
    have eq := uniqueCut unit uk hj hk
    subst k
    exact avoidDigit (by omega) hj hk
  · refine ⟨t,rfl,by rw [Nat.pow_succ];omega,?_⟩
    intro l lt j hj
    by_cases eq : l=n
    · exact bad ⟨j,eq ▸ hj⟩
    exact past l (by omega) j hj

theorem chooseDigits {r c : Nat} (h : 2^r%9=1) (init : Initial c) (n : Nat) (ge : 2≤n) :
    ∃ t, t%9=c ∧ t<3^n ∧ Clear r n t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
  induction k with
  | zero =>
    have : c<9 := by unfold Initial at init;omega
    exact ⟨c,Nat.mod_eq_of_lt this,this,start h init⟩
  | succ k ih =>
    obtain ⟨t,res,lt,ok⟩ := ih (by omega)
    obtain ⟨u,rem,cap,all⟩ := chooseNext (by unfold Initial at init;omega : t%3≠0)
      (by omega : 2≤2+k) lt ok
    exact ⟨u,rem.trans res,cap,all⟩
end Incoming
