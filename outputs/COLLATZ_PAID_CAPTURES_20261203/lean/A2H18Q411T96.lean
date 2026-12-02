import A2H18T93Fusion
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.A2H18Q411T96

open A2MixedWordSeparation (Run run_segment)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open StagedCylinder (Segment compose)

theorem q411_path {Q : Nat} (phase : Q%1024=411) :
    ∃ Y, Y=(729*Q+925)/512 ∧ 0<Y ∧ Y%2=1 ∧ Segment Q Y 6 9 925 := by
  let Y := (729*Q+925)/512
  have book : 512*Y=729*Q+925 := by dsimp [Y]; omega
  have positive : 0<Y := by omega
  have odd : Y%2=1 := by omega
  have valid : ValWord [1,2,1,1,1,3] := by
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  exact ⟨Y,rfl,positive,odd,compile_word [1,2,1,1,1,3]
    (by omega) (by omega) positive odd valid book⟩

private theorem factor_at_least {Y f k : Nat}
    (edge : 3*Y+1=2^f*step Y) (divided : 2^k∣3*Y+1) : k≤f := by
  by_cases enough : k≤f
  · exact enough
  · have lower : f+1≤k := by omega
    exact False.elim ((P5R3S5.exact_reserve (step_odd Y) edge).2
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 lower) divided))

theorem q1435_capture_books {word : List Bool} {N V Q0 z Q j s B : Nat}
    (large : 1000≤V) (oddV : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18)
    (six : Segment z Q 1 6 1) (phase : Q%4096=1435) :
    ∃ Y C f w, Y=(729*Q+925)/512 ∧ 3≤f ∧ step Y<V ∧
      (Q%8192=5531 → step Y<N) ∧
      w=(Y-1)/4 ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Y (j+49) (s+77) C ∧
      Segment N (step Y) (j+50) (s+77+f) (3*C+2^(s+77)) ∧
      Segment w (step Y) 1 (f-2) 1 := by
  have weakPhase : Q%1024=411 := by omega
  obtain ⟨Y,formula,_,odd,tail⟩ := q411_path weakPhase
  have book : 512*Y=729*Q+925 := tail.book
  have qcut := A2H18T93Fusion.first_break_bound large oddV lead run len six
  have height : Y<4*N+1 := by omega
  have pivot : 3*Y+1<8*V := by omega
  obtain ⟨f,_,factor⟩ := P5R3S5.actual_step_factor Y odd
  have phase8 : (2:Nat)^3∣3*Y+1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (3*Y+1)%8=0
    omega
  have enough := factor_at_least factor phase8
  have power : (2:Nat)^3≤2^f := Nat.pow_le_pow_right (by decide) enough
  have less := Nat.mul_le_mul_right (step Y) power
  rw [←factor] at less
  have below : step Y<V := by change 8*step Y≤3*Y+1 at less; omega
  have descent : Q%8192=5531 → step Y<N := by
    intro r
    have phase16 : (2:Nat)^4∣3*Y+1 := by
      apply Nat.dvd_of_mod_eq_zero
      change (3*Y+1)%16=0
      omega
    have stronger := factor_at_least factor phase16
    have p : (2:Nat)^4≤2^f := Nat.pow_le_pow_right (by decide) stronger
    have cut := Nat.mul_le_mul_right (step Y) p
    rw [←factor] at cut
    change 16*step Y≤3*Y+1 at cut
    omega
  have hist := compose (compose (compose (compose origin lead) (run_segment run)) six) tail
  have history : ∃ C, Segment N Y (j+49) (s+77) C :=
    ⟨_, by simpa only [len,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using hist⟩
  obtain ⟨C,pre⟩ := history
  obtain ⟨pos,wo,small,original,source,_⟩ := A2SecondOne.quarter_capture pre height enough factor
  exact ⟨Y,C,f,_,formula,enough,below,descent,rfl,pos,wo,small,pre,original,source⟩

/-- The phase test uses only Q. The 18 physical pairs may occur in any order. -/
theorem q1435_paid {word : List Bool} {N V Q0 z Q j s B : Nat}
    (large : 1000≤V) (oddV : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18)
    (six : Segment z Q 1 6 1) (phase : Q%4096=1435) :
    A2CertifiedLanding.PaidMeeting N := by
  obtain ⟨Y,_,_,w,_,_,_,_,_,pos,wo,small,_,main,aux⟩ :=
    q1435_capture_books large oddV window origin lead run len six phase
  exact ⟨w,step Y,_,_,_,_,_,_,pos,wo,small,step_pos Y,step_odd Y,main,aux⟩

end CollatzCharacterBridge.A2H18Q411T96
