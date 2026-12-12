import A2H18Q123291Readmission

namespace CollatzCharacterBridge.A2H18Q4841883

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2FirstCrossingFusion (Paid HitsBelow)

theorem prefix_books {N Q B : Nat} (entry : Segment N Q 89 140 B)
    (phase : Q%8388608=4841883) :
    let L := 3271963+5668704*(Q/8388608)
    let R := 5521439+9565938*(Q/8388608)
    Segment Q L 11 18 420871 ∧
    Segment N L 100 158 (3^11*B+2^140*420871) ∧
    Segment L R 3 4 23 ∧
    Segment N R 103 162 (3^3*(3^11*B+2^140*420871)+2^158*23) := by
  let L := 3271963+5668704*(Q/8388608)
  let R := 5521439+9565938*(Q/8388608)
  have ql : Segment Q L 11 18 420871 := by
    have valid : ValWord [1,2,1,1,1,3,1,2,1,3,2] := by
      intro a mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    exact compile_word [1,2,1,1,1,3,1,2,1,3,2] (by omega) (by omega)
      (by dsimp [L]; omega) (by dsimp [L]; omega) valid (by
        change 262144*L=177147*Q+420871
        dsimp [L]
        omega)
  have lr : Segment L R 3 4 23 := by
    have valid : ValWord [1,2,1] := by
      intro a mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    exact compile_word [1,2,1] (by dsimp [L]; omega) (by dsimp [L]; omega)
      (by dsimp [R]; omega) (by dsimp [R]; omega) valid (by
        change 16*R=27*L+23
        dsimp [L,R]
        omega)
  exact ⟨ql,compose entry ql,lr,compose (compose entry ql) lr⟩

private theorem edge {X : Nat} (xp : 0<X) (xo : X%2=1) :
    ∃ b : Nat, 1≤b ∧ 3*X+1=2^b*step X ∧ Segment X (step X) 1 b 1 := by
  obtain ⟨b,hb,fact⟩ := P5R3S5.actual_step_factor X xo
  exact ⟨b,hb,fact,⟨A2Header.Physical.edge xp xo (step_pos _) (step_odd _) hb fact,
    fact.symm⟩⟩

private theorem bound_at {X Y n e C h : Nat} (hist : Segment X Y n e C)
    (hmin : h≤e) : 2^h*Y≤3^n*X+C := by
  have hm := Nat.mul_le_mul_right Y
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hmin)
  rwa [hist.book] at hm

/-- The returned disjunction contains the exact original and local books
    for both remaining words, without treating either as a paid case. -/
theorem paid_cross_or_two_words {N L R B : Nat}
    (origin : Segment N L 100 158 B) (initial : Segment L R 3 4 23)
    (large : 3271963≤L) (window : L<2*N+1) (ro : R%2=1) :
    Paid N ∨
      (∃ Y j S C, Segment L Y j S C ∧ HitsBelow L L j ∧
        Segment N Y (100+j) (158+S) (3^j*B+2^158*C)) ∨
      (∃ Y c, 1≤c ∧ c≤2 ∧ 3*R+1=2*step R ∧
        3*step R+1=2^c*Y ∧ Segment L Y 5 (5+c) 287 ∧
        Segment N Y 105 (163+c) (3^5*B+2^158*287)) ∨
      (∃ Y, 3*R+1=4*step R ∧ 3*step R+1=2*Y ∧
        Segment L Y 5 7 319 ∧ Segment N Y 105 165 (3^5*B+2^158*319)) := by
  have book : 16*R=27*L+23 := initial.book
  obtain ⟨b,bpos,factor,first⟩ := edge (show 0<R by omega) ro
  have toR : Segment N R 103 162 (3^3*B+2^158*23) := compose origin initial
  by_cases strong : 3≤b
  · obtain ⟨wpos,wodd,wsmall,main,source,_⟩ :=
      A2SecondOne.quarter_capture toR (by omega : R<4*N+1) strong factor
    exact Or.inl (Or.inr ⟨(R-1)/4,step R,104,162+b,_,1,b-2,1,wpos,wodd,wsmall,
      step_pos _,step_odd _,main,source⟩)
  · let Z := step R
    have tail : Segment L Z 4 (4+b) 85 := compose initial first
    obtain ⟨c,cpos,cfactor,second⟩ := edge (step_pos R) (step_odd R)
    have cross {Y S C : Nat} (localBook : Segment L Y 5 S C) (under : Y<L) :
        Paid N ∨
          (∃ Y j S C, Segment L Y j S C ∧ HitsBelow L L j ∧
            Segment N Y (100+j) (158+S) (3^j*B+2^158*C)) := by
      exact Or.inr ⟨Y,5,S,C,localBook,⟨5,Nat.le_refl _,by
        rw [A2Header.physical_endpoint localBook.physical]
        exact under⟩,compose origin localBook⟩
    rcases (show b=1 ∨ b=2 by omega) with hb | hb
    · rw [hb] at tail
      have localBook : Segment L (step Z) 5 (5+c) 287 := compose tail second
      by_cases cut : 3≤c
      · have bound := bound_at localBook (show 8≤5+c by omega)
        change 256*step Z≤243*L+287 at bound
        rcases cross localBook (by omega) with paid | lower
        · exact Or.inl paid
        · exact Or.inr (Or.inl lower)
      · have whole : Segment N (step Z) 105 (163+c) (3^5*B+2^158*287) := by
          simpa only [←Nat.add_assoc,Nat.reduceAdd] using compose origin localBook
        exact Or.inr (Or.inr (Or.inl ⟨step Z,c,cpos,by omega,
          by simpa only [hb,Nat.pow_one] using factor,cfactor,localBook,whole⟩))
    · rw [hb] at tail
      have localBook : Segment L (step Z) 5 (6+c) 319 := compose tail second
      by_cases cut : 2≤c
      · have bound := bound_at localBook (show 8≤6+c by omega)
        change 256*step Z≤243*L+319 at bound
        rcases cross localBook (by omega) with paid | lower
        · exact Or.inl paid
        · exact Or.inr (Or.inl lower)
      · have eq : c=1 := by omega
        rw [eq] at localBook
        exact Or.inr (Or.inr (Or.inr ⟨step Z,
          by simpa only [hb,Nat.reducePow] using factor,
          by simpa only [eq,Nat.pow_one] using cfactor,localBook,compose origin localBook⟩))

end CollatzCharacterBridge.A2H18Q4841883
