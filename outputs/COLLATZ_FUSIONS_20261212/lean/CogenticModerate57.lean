import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.CogenticModerate57

open A2SecondSwitchWordCompiler (compile_word ValWord)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 120000
set_option maxRecDepth 12000

private theorem stripTwo (h x : Nat) (hd : 81 ∣ 2^h*x) : 81 ∣ x := by
  induction h with
  | zero => simpa using hd
  | succ h ih =>
    rw [Nat.pow_succ, show 2^h*2*x=2*(2^h*x) by ac_rfl] at hd
    obtain ⟨d,hd⟩ := hd
    exact ih ⟨d/2, by omega⟩

theorem reserve_after_ones {B V h : Nat}
    (ones : Segment B V h h (3^h-2^h)) (length : 4≤h) : 81 ∣ V+1 := by
  have twoThree : 2^h≤3^h := Nat.pow_le_pow_left (by decide) h
  have invariant : 2^h*(V+1)=3^h*(B+1) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,ones.book]
    rw [Nat.add_assoc,Nat.sub_add_cancel twoThree]
  apply stripTwo h
  rw [invariant, show h=4+(h-4) by omega, Nat.pow_add]
  exact ⟨3^(h-4)*(B+1), by
    simp only [show (3:Nat)^4=81 by decide, Nat.mul_assoc]⟩

/-- The factor 3433 inverts 729 modulo 4096. Extract the quotient
    from the resulting integer identity. -/
private theorem split_reserve {d Y : Nat} (book : 4096*Y=729*d+26) :
    ∃ b : Nat, d=4096*b+854 := by
  have shift : 4096*(3433*Y)=4096*(611*d+21)+(d+3242) := calc
    _ = 3433*(4096*Y) := by ac_rfl
    _ = 3433*(729*d+26) := by rw [book]
    _ = (4096*611+1)*d+(4096*21+3242) := by
      simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
    _ = _ := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc]
      ac_rfl
  have divisible : 4096 ∣ d+3242 := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right 4096 (611*d+21))).2
    rw [← shift]
    exact Nat.dvd_mul_right _ _
  obtain ⟨e,quotient⟩ := divisible
  cases e with
  | zero => simp at quotient
  | succ b =>
    refine ⟨b,Nat.add_right_cancel (m := 3242) ?_⟩
    simpa only [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.reduceAdd]
      using quotient

private theorem affine_coordinates {V Y b : Nat} (phase : V+1=81*(4096*b+854))
    (book : 4096*Y=729*(4096*b+854)+26) : V=331776*b+69173 ∧ Y=729*b+152 := by
  constructor
  · apply Nat.add_right_cancel (m := 1)
    simpa only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd]
      using phase
  · apply Nat.mul_left_cancel (by decide : 0<4096)
    simpa only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] using book

/-- After the two physical ruptures, the affine identities construct both
    auxiliary segments. The odd endpoints fix every valuation. -/
theorem sources {V Y : Nat} (tail : Segment V Y 2 12 35)
    (reserve : 81 ∣ V+1) :
    let w := (V-1781)/1728
    let z := (V-565)/1024
    0<w ∧ w%2=1 ∧ 0<z ∧ z%2=1 ∧
      V=1728*w+1781 ∧ V=1024*z+565 ∧
      Segment w z 3 4 19 ∧ Segment z Y 2 2 5 ∧ Segment w Y 5 6 251 := by
  obtain ⟨d,phase⟩ := reserve
  have book : 4096*Y=9*V+35 := tail.book
  have dbook : 4096*Y=729*d+26 := calc
    _ = 9*V+35 := book
    _ = 9*(V+1)+26 := by
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.reduceAdd]
    _ = _ := by rw [phase,← Nat.mul_assoc,show (9:Nat)*81=729 by decide]
  obtain ⟨b,split⟩ := split_reserve dbook
  rw [split] at phase dbook
  obtain ⟨vForm,yForm⟩ := affine_coordinates phase dbook
  clear phase dbook book split d
  let w := 192*b+39
  let z := 324*b+67
  have shape : V=1728*w+1781 := by
    rw [vForm]
    simp only [w,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have zv : V=1024*z+565 := by
    rw [vForm]
    simp only [z,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have zBook : 16*z=27*w+19 := by
    simp only [z,w,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have yBook : 4*Y=9*z+5 := by
    rw [yForm]
    simp only [z,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]
  have wp : 0<w := Nat.lt_of_lt_of_le (by decide : 0<39) (Nat.le_add_left _ _)
  have zp : 0<z := Nat.lt_of_lt_of_le (by decide : 0<67) (Nat.le_add_left _ _)
  have wo : w%2=1 := by dsimp only [w]; rw [Nat.add_mod,Nat.mul_mod]; simp
  have zo : z%2=1 := by dsimp only [z]; rw [Nat.add_mod,Nat.mul_mod]; simp
  have vo : V%2=1 := by rw [vForm,Nat.add_mod,Nat.mul_mod]; simp
  have yp : 0<Y := by rw [yForm]; exact Nat.lt_of_lt_of_le (by decide : 0<152) (Nat.le_add_left _ _)
  have yo : Y%2=1 := (A2Header.physical_endpoint tail.physical) ▸ orbit_odd V vo 2
  have run : Segment w z 3 4 19 :=
    compile_word [1,1,2] wp wo zp zo (by simp [ValWord]) zBook
  have endRun : Segment z Y 2 2 5 :=
    compile_word [1,1] zp zo yp yo (by simp [ValWord]) yBook
  have weq : (V-1781)/1728=w := by
    rw [shape,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
  have zeq : (V-565)/1024=z := by
    rw [zv,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]
  dsimp only
  rw [weq,zeq]
  exact ⟨wp,wo,zp,zo,shape,zv,run,endRun,compose run endRun⟩

theorem capture {N V Y j S B : Nat} (history : Segment N V j S B)
    (tail : Segment V Y 2 12 35) (reserve : 81 ∣ V+1) :
    let w := (V-1781)/1728
    (w<N ↔ V<1728*N+1781) ∧
      Segment N Y (j+2) (S+12) (9*B+2^S*35) ∧
      Segment w Y 5 6 251 ∧ (V<1728*N+1781 → A2CertifiedLanding.PaidMeeting N) := by
  obtain ⟨wp,wo,_,_,shape,_,_,_,aux⟩ := sources tail reserve
  have original := compose history tail
  have price : (V-1781)/1728<N ↔ V<1728*N+1781 := calc
    _ ↔ 1728*((V-1781)/1728)<1728*N := (Nat.mul_lt_mul_left (by decide : 0<1728)).symm
    _ ↔ 1728*((V-1781)/1728)+1781<1728*N+1781 := Nat.add_lt_add_iff_right.symm
    _ ↔ _ := by rw [← shape]
  have book : 4096*Y=9*V+35 := tail.book
  have vp : V%2=1 := by
    rw [shape,Nat.add_mod,Nat.mul_mod]
    simp
  have yp : 0<Y := Nat.pos_of_ne_zero (fun h => by simp [h] at book)
  have yo : Y%2=1 := (A2Header.physical_endpoint tail.physical) ▸ orbit_odd V vp 2
  exact ⟨price,original,aux,fun bound =>
    ⟨_,Y,_,_,_,5,6,251,wp,wo,price.mpr bound,yp,yo,original,aux⟩⟩

/-- Every physical occurrence in this interval pays, even though its
primary and original endpoints are above the original N. -/
theorem interval_capture {N B V Y j S C : Nat}
    (history : Segment N B j S C) (ones : Segment B V 16 16 (3^16-2^16))
    (tail : Segment V Y 2 12 35) (lo : 2*N≤B) (hi : 2*B≤5*N) :
    let w := (V-1781)/1728
    let z := (V-565)/1024
    2*N<Y ∧ N<z ∧ w<N ∧
      Segment N Y (j+18) (S+28) (3^18*C+2^S*389124425) ∧
      Segment w Y 5 6 251 ∧ A2CertifiedLanding.PaidMeeting N := by
  have histV := compose history ones
  have reserve := reserve_after_ones ones (by decide)
  obtain ⟨_,_,_,_,vShape,zShape,_,_,_⟩ := sources tail reserve
  obtain ⟨price,histY,source,paid⟩ := capture histV tail reserve
  have bV : 65536*V=43046721*B+42981185 := ones.book
  have bY : 4096*Y=9*V+35 := tail.book
  have lowerV : 1200*N+600≤V := by
    refine Nat.le_of_mul_le_mul_left (c:=65536) ?_ (by decide)
    rw [bV]
    calc
      65536*(1200*N+600) ≤ 43046721*(2*N)+42981185 := by
        simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul]
        exact Nat.add_le_add (Nat.mul_le_mul_right N (by decide)) (by decide)
      _ ≤ 43046721*B+42981185 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) _
  have scaledV : 131072*V=43046721*(2*B)+85962370 := by
    calc
      131072*V = 2*(65536*V) := by simp only [← Nat.mul_assoc,Nat.reduceMul]
      _ = _ := by
        rw [bV]
        simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul]
  have short : V<1728*N+1781 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=131072)
    rw [scaledV]
    calc
      43046721*(2*B)+85962370 ≤ 43046721*(5*N)+85962370 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _
      _ < 131072*(1728*N+1781) := by
        simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul]
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right N (by decide)) (by decide)
  have highY : 2*N<Y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=4096)
    rw [bY]
    calc
      4096*(2*N) < 9*(1200*N+600)+35 := by
        simp only [Nat.mul_add,← Nat.mul_assoc,Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right N (by decide))
          (Nat.lt_add_of_pos_right (by decide : 0<5435))
      _ ≤ 9*V+35 := Nat.add_le_add_right (Nat.mul_le_mul_left _ lowerV) _
  have highZ : N<(V-565)/1024 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=1024)
    have cutoff : 1024*N+565<V :=
      Nat.lt_of_lt_of_le
        (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right N (by decide)) (by decide)) lowerV
    rw [zShape] at cutoff
    exact Nat.lt_of_add_lt_add_right cutoff
  refine ⟨highY,highZ,price.mpr short,?_,source,paid short⟩
  have cost : 9*(3^16*C+2^S*(3^16-2^16))+2^(S+16)*35=
      3^18*C+2^S*389124425 := calc
    _ = (9*3^16)*C+2^S*(9*(3^16-2^16)+2^16*35) := by
      rw [Nat.pow_add 2 S 16]
      simp only [Nat.mul_add]
      ac_rfl
    _ = _ := by
      rw [show (9:Nat)*3^16=3^18 by decide,
        show (9:Nat)*(3^16-2^16)+2^16*35=389124425 by decide]
  rw [←cost]
  exact histY

end CollatzCharacterBridge.CogenticModerate57
