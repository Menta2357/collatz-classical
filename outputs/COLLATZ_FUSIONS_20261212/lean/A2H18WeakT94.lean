import A2MixedExitHeight
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.A2H18WeakT94

open A2MixedWordSeparation (Run run_segment)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open StagedCylinder (Segment compose)

theorem bound_after_six {word : List Bool} {V Q0 z Q : Nat}
    (oddV : V%2=1) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1) :
    2^68*Q+20*2^62≤3^43*V+2673*3^37 := by
  have oddQ0 := orbit_odd V oddV 6
  rw [A2Header.physical_endpoint lead.physical] at oddQ0
  have upper := A2MixedExitHeight.upper_height oddQ0 run
  rw [len] at upper
  have start : 256*(Q0+7)=729*V+2673 := by
    have h : 256*Q0=729*V+881 := lead.book
    omega
  have tail : 64*Q+20=3*(z+7) := by
    have h : 64*Q=3*z+1 := six.book
    omega
  have bound : (256*8^18)*(64*Q+20)≤(3*9^18)*(729*V+2673) := by
    calc
      _ = (3*256)*(8^18*(z+7)) := by rw [tail]; ac_rfl
      _ ≤ (3*256)*(9^18*(Q0+7)) := Nat.mul_le_mul_left _ upper
      _ = _ := by rw [←start]; ac_rfl
  simp only [Nat.reducePow,Nat.reduceMul,Nat.mul_add] at bound ⊢
  omega

private theorem strong_factor {R f h : Nat}
    (factored : 3*R+1=2^f*step R) (reserve : 2^h∣3*R+1) : h≤f := by
  by_cases enough : h≤f
  · exact enough
  · have dv := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : f+1≤h)) reserve
    rw [factored,Nat.pow_succ] at dv
    obtain ⟨k,eq⟩ := dv
    rw [Nat.mul_assoc] at eq
    have even := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<(2:Nat))) eq
    have odd := step_odd R
    omega

private theorem extend_tail {Q R S h : Nat}
    (phys : Segment Q R 4 S 85) (odd : R%2=1)
    (reserve : 2^h∣3*R+1) (duration : 9≤S+h) (cost : 255+2^S≤319) :
    ∃ X F C, 0<X ∧ X%2=1 ∧ 9≤F ∧ C≤319 ∧ Segment Q X 5 F C := by
  obtain ⟨f,positive,factor⟩ := P5R3S5.actual_step_factor R odd
  have enough := strong_factor factor reserve
  have next := P5R3S5.step_segment R f (by omega) odd positive factor
  refine ⟨step R,S+f,255+2^S,step_pos R,step_odd R,by omega,cost,?_⟩
  simpa only [Nat.pow_one,Nat.mul_one,Nat.reduceMul,Nat.reduceAdd] using compose phys next

/-- The two dyadic refinements force a physical continuation with at
    least nine divisions. This calculation is independent of pair order. -/
theorem phase_475_or_123 {Q : Nat} (phase : Q%512=475 ∨ Q%512=123) :
    ∃ X F C, 0<X ∧ X%2=1 ∧ 9≤F ∧ C≤319 ∧ Segment Q X 5 F C := by
  rcases phase with h|h
  · let R := (81*Q+85)/32
    have eq : 32*R=81*Q+85 := by dsimp [R]; omega
    have odd : R%2=1 := by omega
    have reserve : (2:Nat)^4∣3*R+1 := by
      apply Nat.dvd_of_mod_eq_zero
      change (3*R+1)%16=0
      omega
    have valid : ValWord [1,2,1,1] := by
      intro v mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    have seg : Segment Q R 4 5 85 :=
      compile_word [1,2,1,1] (by omega) (by omega) (by omega) odd valid eq
    exact extend_tail seg odd reserve (by decide) (by decide)
  · let R := (81*Q+85)/64
    have eq : 64*R=81*Q+85 := by dsimp [R]; omega
    have odd : R%2=1 := by omega
    have reserve : (2:Nat)^3∣3*R+1 := by
      apply Nat.dvd_of_mod_eq_zero
      change (3*R+1)%8=0
      omega
    have valid : ValWord [1,2,1,2] := by
      intro v mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    have seg : Segment Q R 4 6 85 :=
      compile_word [1,2,1,2] (by omega) (by omega) (by omega) odd valid eq
    exact extend_tail seg odd reserve (by decide) (by decide)

/-- Consumes the exact lead, the physical run, the observed first 6,
    and the dyadic phase. All later valuations are taken from the orbit. -/
theorem descent_475_or_123 {word : List Bool} {N V Q0 z Q j s B : Nat}
    (large : 1020≤N) (oddV : V%2=1) (quota : 100*V≤189*N)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18)
    (six : Segment z Q 1 6 1) (phase : Q%512=475 ∨ Q%512=123) :
    A2CertifiedLanding.Descended N := by
  obtain ⟨X,F,C,positive,odd,enough,ad,tail⟩ := phase_475_or_123 phase
  have major := bound_after_six oddV lead run len six
  have book : 2^F*X=243*Q+C := tail.book
  have power : (2:Nat)^9≤2^F := Nat.pow_le_pow_right (by decide) enough
  have height := Nat.mul_le_mul_right X power
  rw [book] at height
  have reduced : 512*X≤243*Q+319 := by
    change 512*X≤243*Q+C at height
    omega
  have scale := Nat.mul_le_mul_left ((2:Nat)^68) reduced
  simp only [Nat.reducePow,Nat.reduceMul,Nat.mul_add] at major scale
  have small : X<N := by omega
  exact ⟨X,_,_,_,positive,odd,small,compose (compose (compose (compose origin lead)
    (run_segment run)) six) tail⟩

end CollatzCharacterBridge.A2H18WeakT94
