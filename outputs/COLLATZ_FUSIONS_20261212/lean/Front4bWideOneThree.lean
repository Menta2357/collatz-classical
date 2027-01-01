import Front4bWideETwo
import Front4bB8Debt
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bWideOneThree

open StagedCylinder (Segment compose)
open A2FirstCrossingFusion (Paid)
open P5R3S5 (actual_step_factor exact_reserve step_segment)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open Front4bWideETwo (seed terminal)

/-- A physical `(1,3)` at the wide cut is followed by a paid event
    whenever the next valuation is at least five. -/
theorem afterOneThree {N Z K Y j S B a : Nat}
    (low : 23*N<Z) (high : Z<24*N)
    (origin : Segment N Z j S B) (pair : Segment Z K 2 4 5)
    (last : Segment K Y 1 a 1) (strong : 5≤a) :
    Segment N Y (j+3) (S+(4+a)) (27*B+2^S*31) ∧ Paid N := by
  have pairBook : 16*K=9*Z+5 := pair.book
  have yp : 0<Y := (A2Header.physical_endpoint last.physical) ▸ step_pos K
  have yo : Y%2=1 := (A2Header.physical_endpoint last.physical) ▸ step_odd K
  have tail : Segment Z Y 3 (4+a) 31 := compose pair last
  exact ⟨compose origin tail,
    Front4bB8Debt.fromStrongCut (by omega) (by omega) (compose origin pair)
      last strong yp yo⟩

/-- The parameter class `209 mod 256` realizes the physical pair and
    forces a strong next valuation. Both books remain in the paid event. -/
theorem wideClass209 (t : Nat) :
    let i := 209+256*t
    ∃ K Y a, 5≤a ∧ Segment (terminal i) K 2 4 5 ∧
      Segment K Y 1 a 1 ∧
      Segment (seed i) Y 98 (150+a) 316814882933780332167927138871763013558318104065 ∧
      Paid (seed i) := by
  let i := 209+256*t
  let Z := terminal i
  let K := (9*Z+5)/16
  obtain ⟨_,affine,low,high,_,_,_,history⟩ := Front4bWideETwo.history i
  have phase : Z%512=435 := by
    change terminal i%512=435
    rw [affine]
    dsimp only [i]
    rw [Nat.mul_add, ← Nat.mul_assoc]
    have stride : 2*3^96*256=512*3^96 := by decide
    rw [stride, Nat.mul_assoc 512, ← Nat.add_assoc, Nat.add_mod, Nat.mul_mod_right,
      Nat.add_zero, Nat.mod_mod]
  have pairBook : 16*K=9*Z+5 := by dsimp only [K]; omega
  have kz : 0<K := by omega
  have ko : K%2=1 := by omega
  have pair : Segment Z K 2 4 5 :=
    compile_word [1,3] (by omega) (by omega) kz ko (by simp [ValWord]) pairBook
  obtain ⟨a,alive,factor⟩ := actual_step_factor K ko
  have divides : (2:Nat)^5 ∣ 3*K+1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (3*K+1)%32=0
    omega
  have strong : 5≤a := by
    by_cases enough : 5≤a
    · exact enough
    · exact False.elim ((exact_reserve (step_odd K) factor).2
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : a+1≤5)) divides))
  have last := step_segment K a kz ko alive factor
  obtain ⟨origin,paid⟩ := afterOneThree low high history pair last strong
  rw [← Nat.add_assoc] at origin
  exact ⟨K,step K,a,strong,pair,last,origin,paid⟩

end CollatzCharacterBridge.Front4bWideOneThree
