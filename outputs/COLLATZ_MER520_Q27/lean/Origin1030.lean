import EarlyRestriction
import WindowObstruction

namespace Incoming
open TerrasClock (orbit oddCount)
set_option maxHeartbeats 4600000
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

theorem singleShift {n x l e : Nat} (lt : l<e) (short : e<2*3^n)
    (hit : 3^(n+1) ∣ 2^e*x+1) (bad : 3^(n+1) ∣ 2^l*x+1) : False := by
  have high := Nat.dvd_mul_left_of_dvd bad (2^(e-l))
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lt),Nat.mul_one] at high
  have eq : 2^e*x+2^(e-l) = 2^e*x+1+(2^(e-l)-1) := by
    have := Nat.one_le_pow (e-l) 2 (by decide)
    omega
  rw [eq] at high
  have k := order3 n ((Nat.dvd_add_iff_right hit).mpr high)
  have := Nat.le_of_dvd (by omega : 0<e-l) k
  omega

def smallCheck (z j n : Nat) : Bool :=
  (List.range (n+1)).all fun d =>
    (List.range d).all fun l =>
      decide (2^j*3^d≤2^(d+l)*3^oddCount z j ∨ (2^l*orbit z j+1)%3^d≠0)

theorem usingShift {i z j l d : Nat} (h : 9*i+7=2^1030) (form : z=16*i+11)
    (le : j≤1034) (n e : Nat) (low : smallCheck z j n=true)
    (long : 1030≤e) (short : e<2*3^n) (hit : 3^(n+1) ∣ 2^e*orbit z j+1) :
    ¬Win z j l d := by
  intro win
  obtain ⟨_,dvd,cost⟩ := win
  have bounds : l<d ∧ d≤1030 := by
    subst z
    obtain ⟨a,b⟩ := nexoEq (16*i+11) j
    rw [←a] at dvd
    rw [←b] at cost
    exact Min223.bound i 1030 j l d h le dvd cost
  by_cases high : n<d
  · exact singleShift (by omega : l<e) short hit
      (Nat.dvd_trans (Nat.pow_dvd_pow _ high) dvd)
  have checks := List.all_eq_true.mp low d (List.mem_range.mpr (by omega))
  have ok := of_decide_eq_true (List.all_eq_true.mp checks l (List.mem_range.mpr bounds.1))
  exact (ok.resolve_left (Nat.not_le_of_lt cost)) (Nat.mod_eq_zero_of_dvd dvd)

def i1030 : Nat := (2^1030-7)/9
def start1030 : Nat := 16*i1030+11

theorem plateau : Prefix start1030 1034 := by
  have h : 9*i1030+7=2^1030 := by decide +kernel
  intro j le l d win
  have small : j<10 := by
    apply Nat.lt_of_not_ge
    intro ge
    have tail : Win (16*i1030+11) (j-4+1+3) l d := by
      rw [show j-4+1+3=j by omega];exact win
    have eq := logarithmic h (show j-4≤1030 by omega) tail
    have cap := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 6≤j-4)
    omega
  have use (n e : Nat) (chk : smallCheck start1030 j n=true) (long : 1030≤e)
      (short : e<2*3^n) (hit : 3^(n+1) ∣ 2^e*orbit start1030 j+1) : False :=
    usingShift h rfl le n e chk long short hit win
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9
      by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have dvd : 3 ∣ 2^l*orbit start1030 0+1 :=
      Nat.dvd_trans (Nat.pow_dvd_pow 3 win.1) win.2.1
    have md := Nat.mod_eq_zero_of_dvd dvd
    rw [Nat.add_mod,Nat.mul_mod,show orbit start1030 0%3=0 by decide +kernel,Nat.mul_zero] at md
    omega
  · exact use 7 1900 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 3354 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 3355 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 1964 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 3594 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 2070 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 3834 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 7 3564 (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  · exact use 8 5346 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- A genuine member with the right arithmetic size and a long all-shifts
    prefix. Neither first failure nor optimality is claimed here. -/
theorem witness1030 :
    9*i1030+7=2^1030 ∧ MCycle.B≤start1030 ∧ 16*i1030<9*(start1030+1) ∧
    MCycle.survive start1030 ∧ start1030%16≠3 ∧ start1030%729≠91 ∧
    start1030%19683≠6766 ∧ orbit start1030 4=27*i1030+20 ∧
    (∀ n, 0<n → n≤1034 → 2^n<3^oddCount start1030 n) ∧ Prefix start1030 1034 := by
  have h : 9*i1030+7=2^1030 := by decide +kernel
  refine ⟨h,by decide +kernel,by decide +kernel,by unfold MCycle.survive; decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,(MCycle.hook i1030).1,?_,plateau⟩
  exact fun n pos le => MCycle.longStart h pos le
end Incoming
