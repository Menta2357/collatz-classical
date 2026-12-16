import A2NormalizedPair

namespace CollatzCharacterBridge.A2SecondSwitchExit

open A2NormalizedPair (PairA PairB normalize normalize_relation)
open StagedCylinder (Segment)

def InMix (x : Nat) : Prop := ∃ y, PairA x y ∨ PairB x y

theorem mix_phase {x : Nat} (pos : 0<x) (odd : x%2=1) :
    InMix x ↔ x%16=11 ∨ x%16=9 := by
  unfold InMix
  rw [A2NormalizedPair.mixed_iff pos odd]
  have phase := normalize_relation odd
  omega

private theorem a_phase {x y : Nat} (pos : 0<x) (odd : x%2=1) (p : PairA x y) :
    x%16=11 := by
  have h := (A2NormalizedPair.a_iff pos odd).mp ⟨y,p⟩
  have phase := normalize_relation odd
  omega

private theorem b_phase {x y : Nat} (pos : 0<x) (odd : x%2=1) (p : PairB x y) :
    x%16=9 := by
  have h := (A2NormalizedPair.b_iff pos odd).mp ⟨y,p⟩
  have phase := normalize_relation odd
  omega

private theorem one_strong {u c : Nat} (positive : 0<u) (phase : u%4=3)
    (divides : 2^c ∣ 3*((3*u+1)/2)+1) :
    ∃ b v, c≤b ∧ v%2=1 ∧ Segment u v 2 (1+b) 5 := by
  let z := (3*u+1)/2
  have hz : 0<z := by dsimp [z]; omega
  have hzo : z%2=1 := by dsimp [z]; omega
  have hf : 3*u+1=2*z := by dsimp [z]; omega
  have one : Segment u z 1 1 1 :=
    ⟨A2Header.Physical.edge positive (by omega) hz hzo (by decide) hf,hf.symm⟩
  obtain ⟨b,hb,fb⟩ := P5R3S5.actual_step_factor z hzo
  have hnot := (P5R3S5.exact_reserve (step_odd z) fb).2
  have bound : c≤b := by
    by_cases h : c≤b
    · exact h
    exact False.elim (hnot (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b+1≤c)) divides))
  have h := StagedCylinder.compose one (P5R3S5.step_segment z b hz hzo hb fb)
  exact ⟨b,step z,bound,step_odd z,by simpa only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul,
    Nat.mul_one] using h⟩

theorem forty_phase {b v z : Nat} (bound : 3≤b) (odd : v%2=1)
    (rel : z=27*2^(b-2)*v+29) :
    (z%16=11 ∨ z%16=9) ↔ (b=3 ∧ v%8=5) ∨ (b=4 ∧ v%4=1) := by
  by_cases h3 : b=3
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  by_cases h4 : b=4
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  by_cases h5 : b=5
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 2 (show 4≤b-2 by omega)
  have hz : z=16*(27*c*v)+29 := by
    rw [rel,hc]
    change 27*(16*c)*v+29=16*(27*c*v)+29
    congr 1 <;> ac_rfl
  omega

theorem quarter_phase {b v z : Nat} (bound : 5≤b) (odd : v%2=1)
    (rel : z=27*2^(b-4)*v+67) :
    (z%16=11 ∨ z%16=9) ↔ (b=5 ∧ v%8=1) ∨ b=7 := by
  by_cases h5 : b=5
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  by_cases h6 : b=6
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  by_cases h7 : b=7
  · subst b; simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at rel
    omega
  obtain ⟨c,hc⟩ := Nat.pow_dvd_pow 2 (show 4≤b-4 by omega)
  have hz : z=16*(27*c*v)+67 := by
    rw [rel,hc]
    change 27*(16*c)*v+67=16*(27*c*v)+67
    congr 1 <;> ac_rfl
  omega

theorem forty_b {y u z : Nat} (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (rel : y=27*u+40) (pair : PairB y z) :
    ∃ b v, 3≤b ∧ v%2=1 ∧ Segment u v 2 (1+b) 5 ∧ z=27*2^(b-2)*v+29 ∧
      (InMix z ↔ (b=3 ∧ v%8=5) ∨ (b=4 ∧ v%4=1)) := by
  have ypmod := b_phase yp yo pair
  have umod : u%16=3 := by omega
  have phase : (3*((3*u+1)/2)+1)%8=0 := by omega
  obtain ⟨b,v,bl,vo,src⟩ := one_strong (c:=3) up (by omega) (Nat.dvd_of_mod_eq_zero phase)
  have orig := (A2NormalizedPair.b_certificate yp yo pair).1.book
  change 8*z=9*y+7 at orig
  have book := src.book
  change 2^(1+b)*v=9*u+5 at book
  have factor : 2^(1+b)=8*2^(b-2) := by
    rw [show 1+b=3+(b-2) by omega,Nat.pow_add]
  rw [factor] at book
  have translated : z=27*2^(b-2)*v+29 := by
    have scaled := congrArg (27*·) book
    dsimp only at scaled
    rw [show 27*(8*2^(b-2)*v)=8*(27*2^(b-2)*v) by ac_rfl] at scaled
    omega
  obtain ⟨mid,mp,mo,zp,zo,f1,f2⟩ := pair
  exact ⟨b,v,bl,vo,src,translated,(mix_phase zp zo).trans (forty_phase bl vo translated)⟩

theorem quarter_a {y u z : Nat} (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (rel : 4*y=27*u+251) (pair : PairA y z) :
    ∃ b v, 5≤b ∧ v%2=1 ∧ Segment u v 2 (1+b) 5 ∧ z=27*2^(b-4)*v+67 ∧
      (InMix z ↔ (b=5 ∧ v%8=1) ∨ b=7) := by
  have ypmod := a_phase yp yo pair
  have umod : u%64=35 := by omega
  have phase : (3*((3*u+1)/2)+1)%32=0 := by omega
  obtain ⟨b,v,bl,vo,src⟩ := one_strong (c:=5) up (by omega) (Nat.dvd_of_mod_eq_zero phase)
  have orig := (A2NormalizedPair.a_certificate yp yo pair).1.book
  change 8*z=9*y+5 at orig
  have book := src.book
  change 2^(1+b)*v=9*u+5 at book
  have factor : 2^(1+b)=32*2^(b-4) := by
    rw [show 1+b=5+(b-4) by omega,Nat.pow_add]
  rw [factor] at book
  have translated : z=27*2^(b-4)*v+67 := by
    have scaled := congrArg (27*·) book
    dsimp only at scaled
    rw [show 27*(32*2^(b-4)*v)=32*(27*2^(b-4)*v) by ac_rfl] at scaled
    omega
  obtain ⟨mid,mp,mo,zp,zo,f1,f2⟩ := pair
  exact ⟨b,v,bl,vo,src,translated,(mix_phase zp zo).trans (quarter_phase bl vo translated)⟩

theorem forty_b_histories {N w y u z j S B k R C : Nat}
    (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (orig : Segment N y j S B) (source : Segment w u k R C)
    (rel : y=27*u+40) (pair : PairB y z) :
    ∃ b v, 3≤b ∧ Segment N z (j+2) (S+3) (9*B+7*2^S) ∧
      Segment w v (k+2) (R+(1+b)) (9*C+5*2^R) ∧
      z=27*2^(b-2)*v+29 ∧ (InMix z ↔ (b=3 ∧ v%8=5) ∨ (b=4 ∧ v%4=1)) := by
  obtain ⟨b,v,bl,_,ss,eq,phase⟩ := forty_b yp yo up rel pair
  exact ⟨b,v,bl,
    P5R3S5.transport orig (A2NormalizedPair.b_certificate yp yo pair).1,
    P5R3S5.transport source ss,eq,phase⟩

theorem quarter_a_histories {N w y u z j S B k R C : Nat}
    (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (orig : Segment N y j S B) (source : Segment w u k R C)
    (rel : 4*y=27*u+251) (pair : PairA y z) :
    ∃ b v, 5≤b ∧ Segment N z (j+2) (S+3) (9*B+5*2^S) ∧
      Segment w v (k+2) (R+(1+b)) (9*C+5*2^R) ∧
      z=27*2^(b-4)*v+67 ∧ (InMix z ↔ (b=5 ∧ v%8=1) ∨ b=7) := by
  obtain ⟨b,v,bl,_,ss,eq,phase⟩ := quarter_a yp yo up rel pair
  exact ⟨b,v,bl,
    P5R3S5.transport orig (A2NormalizedPair.a_certificate yp yo pair).1,
    P5R3S5.transport source ss,eq,phase⟩

/-- The complementary pair for (0,40) moves to (0,22) at the same local clocks. -/
theorem forty_a_histories {N w y u z j S B k R C : Nat}
    (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (orig : Segment N y j S B) (source : Segment w u k R C)
    (rel : y=27*u+40) (pair : PairA y z) :
    ∃ v, Segment N z (j+2) (S+3) (9*B+5*2^S) ∧
      Segment w v (k+2) (R+3) (9*C+7*2^R) ∧ z=27*v+22 := by
  have ymod := a_phase yp yo pair
  have umod : u%16=9 := by omega
  have uodd : u%2=1 := by omega
  have un := normalize_relation uodd
  obtain ⟨v,p⟩ := (A2NormalizedPair.b_iff up uodd).mpr (by omega)
  have so := (A2NormalizedPair.a_certificate yp yo pair).1
  have ss := (A2NormalizedPair.b_certificate up uodd p).1
  have b1 := so.book
  have b2 := ss.book
  change 8*z=9*y+5 at b1
  change 8*v=9*u+7 at b2
  exact ⟨v,P5R3S5.transport orig so,P5R3S5.transport source ss,by omega⟩

/-- The complementary pair for (2,251) moves to (2,269). -/
theorem quarter_b_histories {N w y u z j S B k R C : Nat}
    (yp : 0<y) (yo : y%2=1) (up : 0<u)
    (orig : Segment N y j S B) (source : Segment w u k R C)
    (rel : 4*y=27*u+251) (pair : PairB y z) :
    ∃ v, Segment N z (j+2) (S+3) (9*B+7*2^S) ∧
      Segment w v (k+2) (R+3) (9*C+5*2^R) ∧ 4*z=27*v+269 := by
  have ymod := b_phase yp yo pair
  have umod : u%64=11 := by omega
  have uodd : u%2=1 := by omega
  have un := normalize_relation uodd
  obtain ⟨v,p⟩ := (A2NormalizedPair.a_iff up uodd).mpr (by omega)
  have so := (A2NormalizedPair.b_certificate yp yo pair).1
  have ss := (A2NormalizedPair.a_certificate up uodd p).1
  have b1 := so.book
  have b2 := ss.book
  change 8*z=9*y+7 at b1
  change 8*v=9*u+5 at b2
  exact ⟨v,P5R3S5.transport orig so,P5R3S5.transport source ss,by omega⟩

/-- On the b=7 branch, a second A is physically forced. -/
theorem quarter_seven {z v : Nat} (vOdd : v%2=1) (rel : z=216*v+67) :
    ∃ next, Segment z next 2 3 5 ∧ next=243*v+76 := by
  have odd : z%2=1 := by omega
  have zp : 0<z := by omega
  have h := normalize_relation odd
  obtain ⟨next,p⟩ := (A2NormalizedPair.a_iff zp odd).mpr (by omega)
  have seg := (A2NormalizedPair.a_certificate zp odd p).1
  have book := seg.book
  change 8*next=9*z+5 at book
  exact ⟨next,seg,by omega⟩

end CollatzCharacterBridge.A2SecondSwitchExit
