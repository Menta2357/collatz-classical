import Q81GrowingOneDecision

namespace CollatzCharacterBridge.Q81R5FirstThree

open StagedCylinder (Segment compose)
open TwosCompression (Twos)

set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

abbrev Reduced (N Q : Nat) :=
  Q81RechargeDoseClosure.Settled N Q ∨ Front4bB8Weak.Outcome N Q

/-- Every constructor retains the actual three edges and the absolute book. -/
inductive Frontier (N Y j S C : Nat) : Prop
  | after311 {A B U : Nat} :
      Segment Y A 1 3 1 → Segment A B 1 1 1 → Segment B U 1 1 1 →
      Segment N U (j+3) (S+5) (27*C+2^S*49) → Frontier N Y j S C
  | after312 {A B U : Nat} :
      Segment Y A 1 3 1 → Segment A B 1 1 1 → Segment B U 1 2 1 →
      Segment N U (j+3) (S+6) (27*C+2^S*49) → Frontier N Y j S C
  | after321 {A B U : Nat} :
      Segment Y A 1 3 1 → Segment A B 1 2 1 → Segment B U 1 1 1 →
      Segment N U (j+3) (S+6) (27*C+2^S*65) → Frontier N Y j S C

private theorem bits {x y a : Nat} (edge : Segment x y 1 a 1) :
    0<y ∧ y%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem scaled {x y a b : Nat} (edge : Segment x y 1 a 1) (le : b≤a) :
    2^b*y≤3*x+1 :=
  edge.book ▸ Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) le)

private theorem belowThree {N Q U j S C : Nat} (large : 2048≤N) (qLo : 8*N≤Q)
    (origin : Segment N U j S C) (hp : 0<U) (ho : U%2=1) (small : U<3*N) :
    Reduced N Q :=
  Or.inr (Front4bB8Weak.consumeUnderThree (by omega) (by omega) small hp ho origin)

private theorem b8 {N Q U j S C : Nat} (qLo : 8*N≤Q)
    (origin : Segment N U j S C) (hp : 0<U) (ho : U%2=1)
    (phase : U%9=2) (small : U<8*N) : Reduced N Q := by
  by_cases low : U<N
  · exact Or.inl (Or.inl (Or.inl ⟨U,_,_,_,hp,ho,low,origin⟩))
  exact Or.inl (Or.inr ⟨U,_,_,_,origin,by omega,Or.inl ⟨by omega,small,ho,phase⟩⟩)

private theorem twosLeAt {T d k : Nat} (run : Twos T d) (before : k≤d) :
    orbit T d≤orbit T k := by
  induction d with
  | zero =>
    have eq : k=0 := by omega
    exact eq.symm ▸ Nat.le_refl _
  | succ d ih =>
    by_cases atEnd : k=d+1
    · exact atEnd.symm ▸ Nat.le_refl _
    have edge := run d (by omega)
    have reduced : orbit T (d+1)≤orbit T d := by omega
    exact Nat.le_trans reduced (ih (fun i hi => run i (by omega)) (by omega))

private theorem afterOne {N Q Y A B j S C : Nat} (large : 2048≤N) (qLo : 8*N≤Q)
    (cap : 4*Y<101*N) (phaseA : A%9=2) (hist : Segment N Y j S C)
    (first : Segment Y A 1 3 1) (one : Segment A B 1 1 1) :
    Reduced N Q ∨ Frontier N Y j S C := by
  obtain ⟨c,live,after⟩ := Q81HighConsumers.physical_next B (bits one).1 (bits one).2
  let U := step B
  have hA : 8*A=3*Y+1 := first.book
  have hB : 2*B=3*A+1 := one.book
  have full := compose (compose (compose hist first) one) after
  by_cases high : 4≤c
  · have bound : 16*U≤3*B+1 := scaled after high
    exact Or.inl (belowThree large qLo full (step_pos B) (step_odd B) (by omega))
  by_cases three : c=3
  · subst c
    have hU : 8*U=3*B+1 := after.book
    have phaseB : B%9=8 := by omega
    exact Or.inl (b8 qLo full (step_pos B) (step_odd B) (by omega) (by omega))
  by_cases isOne : c=1
  · subst c
    have tail : Segment Y U 3 5 49 := compose (compose first one) after
    exact Or.inr (.after311 first one after (compose hist tail))
  have two : c=2 := by omega
  subst c
  have tail : Segment Y U 3 6 49 := compose (compose first one) after
  exact Or.inr (.after312 first one after (compose hist tail))

private theorem afterTwo {N Q Y A B j S C : Nat} (large : 2048≤N) (qLo : 8*N≤Q)
    (_low : 25*N<Y) (cap : 4*Y<101*N) (hist : Segment N Y j S C)
    (first : Segment Y A 1 3 1) (two : Segment A B 1 2 1) :
    Reduced N Q ∨ Frontier N Y j S C := by
  have hA : 8*A=3*Y+1 := first.book
  have hB : 4*B=3*A+1 := two.book
  have bigB : 1<B := by omega
  obtain ⟨d,c,twos,live,neq,after⟩ := Q81RunTwoFrontier.firstOther B bigB (bits two).2
  let V := orbit B d
  let U := step V
  change Segment V U 1 c 1 at after
  have bank : Segment B V d (2*d) (4^d-3^d) :=
    A2LongDosePhysicalWordBridge.twos_segment_of_word (bits two).1 (bits two).2 twos
  have full := compose (compose (compose (compose hist first) two) bank) after
  by_cases one : c=1
  · subst c
    by_cases empty : d=0
    · subst d
      have tail : Segment Y (step B) 3 6 65 := compose (compose first two) after
      exact Or.inr (.after321 first two after (compose hist tail))
    have firstDose : 4*orbit B 1=3*B+1 := (twos 0 (by omega)).symm
    have smaller : V≤orbit B 1 := twosLeAt twos (by omega)
    have lastDose := twos (d-1) (by omega)
    rw [show d-1+1=d by omega] at lastDose
    change 3*orbit B (d-1)+1=4*V at lastDose
    have phaseV : V%3=1 := by omega
    have hU : 2*U=3*V+1 := after.book
    exact Or.inl (b8 qLo full (step_pos V) (step_odd V) (by omega) (by omega))
  have high : 3≤c := by omega
  have bound : 8*U≤3*V+1 := scaled after high
  have reduced : V≤B := twosLeAt twos (Nat.zero_le d)
  exact Or.inl (belowThree large qLo full (step_pos V) (step_odd V) (by omega))

/-- Consume the first valuation 3 up to exactly three explicitly recorded
weak frontiers. All bound comparisons use the same historical N and Q. -/
theorem classify {N Q Y A j S C : Nat} (large : 2048≤N) (qLo : 8*N≤Q)
    (low : 25*N<Y) (cap : 4*Y<101*N) (phase : Y%27=20)
    (hist : Segment N Y j S C) (first : Segment Y A 1 3 1) :
    Reduced N Q ∨ Frontier N Y j S C := by
  obtain ⟨b,live,after⟩ := Q81HighConsumers.physical_next A (bits first).1 (bits first).2
  let B := step A
  have hA : 8*A=3*Y+1 := first.book
  have phaseA : A%9=2 := by omega
  by_cases one : b=1
  · subst b
    exact afterOne large qLo cap phaseA hist first after
  by_cases two : b=2
  · subst b
    exact afterTwo large qLo low cap hist first after
  have full := compose (compose hist first) after
  by_cases three : b=3
  · subst b
    have hB : 8*B=3*A+1 := after.book
    exact Or.inl (b8 qLo full (step_pos A) (step_odd A) (by omega) (by omega))
  have bound : 16*B≤3*A+1 := scaled after (by omega : 4≤b)
  exact Or.inl (belowThree large qLo full (step_pos A) (step_odd A) (by omega))

end CollatzCharacterBridge.Q81R5FirstThree
