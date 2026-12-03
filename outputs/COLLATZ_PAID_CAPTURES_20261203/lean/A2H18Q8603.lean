import A2Q411F1Adaptive

namespace CollatzCharacterBridge.A2H18Q8603
open A2MixedWordSeparation (Run run_segment)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open FixedSourceRun (Ones ones_prefix)
open StagedCylinder (Segment compose)

theorem q8603_path {Q : Nat} (phase : Q%16384=8603) :
    ∃ X, Segment Q X 9 13 36751 ∧ X=20675+39366*(Q/16384) := by
  let X := 20675+39366*(Q/16384)
  have book : 8192*X=19683*Q+36751 := by dsimp [X]; omega
  have valid : ValWord [1,2,1,1,1,3,1,2,1] := by
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  exact ⟨X,compile_word [1,2,1,1,1,3,1,2,1]
    (by omega) (by omega) (by dsimp [X]; omega) (by dsimp [X]; omega) valid book,rfl⟩

private theorem next_at_least {Q X p S C h : Nat}
    (pre : Segment Q X p S C) (xp : 0<X) (xo : X%2=1)
    (divided : 2^h∣3*X+1) :
    ∃ f, h≤f ∧ Segment Q (step X) (p+1) (S+f) (3*C+2^S) := by
  obtain ⟨f,fp,factor⟩ := P5R3S5.actual_step_factor X xo
  have bound : h≤f := by
    by_cases enough : h≤f
    · exact enough
    · have less : f+1≤h := by omega
      exact False.elim ((P5R3S5.exact_reserve (step_odd X) factor).2
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 less) divided))
  have edge : Segment X (step X) 1 f 1 :=
    ⟨A2Header.Physical.edge xp xo (step_pos X) (step_odd X) fp factor,factor.symm⟩
  exact ⟨f,bound,by simpa only [Nat.pow_one,Nat.mul_one] using compose pre edge⟩

theorem c_ge_four_descends {Q V N : Nat} (large : 1020≤N)
    (quota : 100*V≤189*N) (qcut : 8*Q<9*V) (phase : Q%131072=57755) :
    ∃ K c, 4≤c ∧ Segment Q K 10 (13+c) 118445 ∧ K<N := by
  obtain ⟨X,pre,shape⟩ := q8603_path (show Q%16384=8603 by omega)
  have book : 8192*X=19683*Q+36751 := pre.book
  have divided : (2:Nat)^4∣3*X+1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (3*X+1)%16=0
    omega
  obtain ⟨c,cmin,full⟩ := next_at_least pre (by omega) (by omega) divided
  have power : (2:Nat)^17≤2^(13+c) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := Nat.mul_le_mul_right (step X) power
  rw [full.book] at bound
  change 131072*step X≤59049*Q+118445 at bound
  exact ⟨step X,c,cmin,full,by omega⟩

theorem c_three_path {Q : Nat} (phase : Q%131072=123291) :
    ∃ K, Segment Q K 10 16 118445 ∧ K=111089+118098*(Q/131072) := by
  let K := 111089+118098*(Q/131072)
  have book : 65536*K=59049*Q+118445 := by dsimp [K]; omega
  have valid : ValWord [1,2,1,1,1,3,1,2,1,3] := by
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  exact ⟨K,compile_word [1,2,1,1,1,3,1,2,1,3]
    (by omega) (by omega) (by dsimp [K]; omega) (by dsimp [K]; omega) valid book,rfl⟩

theorem c_three_d_ge_three_descends {Q V N : Nat}
    (large : 1000≤V) (window : V<2*N+1) (qcut : 8*Q<9*V)
    (phase : Q%524288=385435) :
    ∃ L d, 3≤d ∧ Segment Q L 11 (16+d) 420871 ∧ L<N := by
  obtain ⟨K,pre,shape⟩ := c_three_path (show Q%131072=123291 by omega)
  have book : 65536*K=59049*Q+118445 := pre.book
  have divided : (2:Nat)^3∣3*K+1 := by
    apply Nat.dvd_of_mod_eq_zero
    change (3*K+1)%8=0
    omega
  obtain ⟨d,dmin,full⟩ := next_at_least pre (by omega) (by omega) divided
  have power : (2:Nat)^19≤2^(16+d) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := Nat.mul_le_mul_right (step K) power
  rw [full.book] at bound
  change 524288*step K≤177147*Q+420871 at bound
  exact ⟨step K,d,dmin,full,by omega⟩

theorem c_three_d_two_crosses_pivot {Q V : Nat}
    (qcut : 8*Q<9*V) (phase : Q%524288=123291) :
    ∃ L, Segment Q L 11 18 420871 ∧ L<V := by
  obtain ⟨K,pre,shape⟩ := c_three_path (show Q%131072=123291 by omega)
  have book : 65536*K=59049*Q+118445 := pre.book
  let L := (3*K+1)/4
  have balance : 4*L=3*K+1 := by dsimp [L]; omega
  have lo : L%2=1 := by omega
  have edge : Segment K L 1 2 1 :=
    ⟨A2Header.Physical.edge (by omega) (by omega) (by omega) lo (by decide) balance.symm,balance⟩
  have full : Segment Q L 11 18 420871 := compose pre edge
  have terminal : 262144*L=177147*Q+420871 := full.book
  exact ⟨L,full,by omega⟩

theorem c_three_d_one_path {Q V N : Nat}
    (window : V<2*N+1) (qcut : 8*Q<9*V)
    (phase : Q%262144=254363) :
    ∃ L, Segment Q L 11 17 420871 ∧ L+1=18*(19099+19683*(Q/262144)) ∧ 2*(L+1)≤9*N := by
  let L := 18*(19099+19683*(Q/262144))-1
  have book : 131072*L=177147*Q+420871 := by dsimp [L]; omega
  have valid : ValWord [1,2,1,1,1,3,1,2,1,3,1] := by
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  exact ⟨L,compile_word [1,2,1,1,1,3,1,2,1,3,1]
    (by omega) (by omega) (by dsimp [L]; omega) (by dsimp [L]; omega) valid book,
    by dsimp [L]; omega,by omega⟩

private theorem from_reserve {N L j s B v : Nat}
    (history : Segment N L j s B) (vp : 0<v) (base : L+1=18*v)
    (budget : 2*(L+1)≤9*N) :
    ∃ m b, Ones L m ∧ 2≤b ∧ 3*orbit L m+1=2^b*orbit L (m+1) ∧
      (b=2 ∨ A2CertifiedLanding.PaidMeeting N) := by
  obtain ⟨m,factor⟩ := oddPart_factor v vp
  let d := oddPart v
  obtain ⟨dp,od⟩ := oddPart_pos_and_odd v vp
  have split : L+1=18*(2^m*d) := by rw [base,factor]
  have aligned : 2^(m+1)*(9*d)=18*(2^m*d) := by
    rw [Nat.pow_succ]
    change 2^m*2*(9*d)=(2*9)*(2^m*d)
    ac_rfl
  have shape : L=2^(m+1)*(9*d)-1 := by omega
  have ⟨endpoint,ones⟩ := ones_prefix m (9*d) (by omega)
  rw [←shape] at endpoint ones
  have endAlign : 2*3^m*(9*d)=18*(3^m*d) := by
    change 2*3^m*(9*d)=(2*9)*(3^m*d)
    ac_rfl
  have phase : orbit L m%4=1 := by
    rw [endpoint,endAlign]
    have pd : 0<3^m*d := Nat.mul_pos (Nat.pow_pos (by decide)) dp
    have three : (3:Nat)^m%2=1 := by simp [Nat.pow_mod]
    have prod : (3^m*d)%2=1 := by rw [Nat.mul_mod,three,od]
    omega
  have lo : L%2=1 := by omega
  obtain ⟨b,bp,physical⟩ := P5R3S5.actual_step_factor (orbit L m) (orbit_odd L lo m)
  change 3*orbit L m+1=2^b*orbit L (m+1) at physical
  have two : 2≤b := by
    by_cases one : b=1
    · rw [one,Nat.pow_one] at physical
      have odd := orbit_odd L lo (m+1)
      omega
    · omega
  refine ⟨m,b,ones,two,physical,?_⟩
  by_cases weak : b=2
  · exact Or.inl weak
  · exact Or.inr (A2Q411F1Adaptive.scaled_ones_capture history dp split budget (by omega) physical)

/-- Any physical order of the eighteen pairs is admitted. The original
    history and the history of the smaller source run on separate clocks. -/
theorem c_three_d_one_adaptive {word : List Bool} {N V Q0 z Q j s B : Nat}
    (large : 1000≤V) (oddV : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (phase : Q%262144=254363) :
    ∃ L C m b, Segment N L (j+54) (s+85) C ∧ Ones L m ∧ 2≤b ∧
      3*orbit L m+1=2^b*orbit L (m+1) ∧ (b=2 ∨ A2CertifiedLanding.PaidMeeting N) := by
  obtain ⟨L,tail,split,budget⟩ := c_three_d_one_path window
    (A2H18T93Fusion.first_break_bound large oddV lead run len six) phase
  have full := compose (compose (compose (compose origin lead) (run_segment run)) six) tail
  have history : ∃ C, Segment N L (j+54) (s+85) C :=
    ⟨_,by simpa only [len,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using full⟩
  obtain ⟨C,hist⟩ := history
  obtain ⟨m,b,ones,bmin,fact,result⟩ := from_reserve hist (by omega) split budget
  exact ⟨L,C,m,b,hist,ones,bmin,fact,result⟩

theorem c_two_d_ge_three_paid {word : List Bool} {N V Q0 z Q j s B : Nat}
    (largeV : 1000≤V) (oddV : V%2=1) (quota : 100*V≤189*N)
    (origin : Segment N V j s B) (lead : Segment V Q0 6 8 881)
    (run : Run word Q0 z) (len : word.length=18) (six : Segment z Q 1 6 1)
    (phase : Q%262144=221595) :
    ∃ K C d w, 3≤d ∧ step K<V ∧ (Q%524288=483739 → step K<N) ∧
      w=(K-1)/4 ∧ 0<w ∧ w%2=1 ∧ w<N ∧ Segment N K (j+53) (s+83) C ∧
      Segment N (step K) (j+54) (s+83+d) (3*C+2^(s+83)) ∧
      Segment w (step K) 1 (d-2) 1 := by
  let K := 45031+118098*(Q/65536)
  have book : 32768*K=59049*Q+118445 := by dsimp [K]; omega
  have ko : K%2=1 := by dsimp [K]; omega
  have kp : 0<K := by dsimp [K]; omega
  have valid : ValWord [1,2,1,1,1,3,1,2,1,2] := by
    intro a mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  have pre : Segment Q K 10 15 118445 :=
    compile_word [1,2,1,1,1,3,1,2,1,2] (by omega) (by omega) kp ko valid book
  have qcut := A2H18T93Fusion.first_break_bound largeV oddV lead run len six
  obtain ⟨d,_,factor⟩ := P5R3S5.actual_step_factor K ko
  have powerBound {h : Nat} (needed : 2^h∣3*K+1) : h≤d := by
    by_cases enough : h≤d
    · exact enough
    · have less : d+1≤h := by omega
      exact False.elim ((P5R3S5.exact_reserve (step_odd K) factor).2
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 less) needed))
  have dmin : 3≤d := powerBound (by
    apply Nat.dvd_of_mod_eq_zero
    change (3*K+1)%8=0
    omega)
  have eight : (2:Nat)^3≤2^d := Nat.pow_le_pow_right (by decide) dmin
  have bound := Nat.mul_le_mul_right (step K) eight
  rw [←factor] at bound
  have descends : Q%524288=483739 → step K<N := by
    intro phase16
    have dFour : 4≤d := powerBound (by
      apply Nat.dvd_of_mod_eq_zero
      change (3*K+1)%16=0
      omega)
    have sixteen : (2:Nat)^4≤2^d := Nat.pow_le_pow_right (by decide) dFour
    have stronger := Nat.mul_le_mul_right (step K) sixteen
    rw [←factor] at stronger
    omega
  have full := compose (compose (compose (compose origin lead) (run_segment run)) six) pre
  have history : ∃ C, Segment N K (j+53) (s+83) C :=
    ⟨_,by simpa only [len,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using full⟩
  obtain ⟨C,hist⟩ := history
  obtain ⟨wp,wo,small,main,source,_⟩ :=
    A2SecondOne.quarter_capture hist (by omega : K<4*N+1) dmin factor
  exact ⟨K,C,d,(K-1)/4,dmin,by omega,descends,rfl,wp,wo,small,hist,main,source⟩

end CollatzCharacterBridge.A2H18Q8603
