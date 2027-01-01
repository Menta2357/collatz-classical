import Front4bAdaptiveRecharge

namespace CollatzCharacterBridge.Front4bNegativePeriod

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open TwosCompression (Twos)
open Front4bWideOverrun (Progress consumePhaseOne)

set_option maxHeartbeats 650000
set_option maxRecDepth 16000

abbrev cost : Nat := 16234477

def reserve (x : Nat) : Nat := 588665*x+cost

def letters : List Nat := [1,2,2,1,1,2,2,1,1,2,2,1,2,2]

def lateLetters : List Nat := [1,2,2,1,1,2,2,1,1,2,2,1,2,3]

private theorem shiftOne {x y : Nat} (physical : Segment x y 14 22 cost) :
    4194304*reserve y=4782969*reserve x := by
  have book : 4194304*y=4782969*x+16234477 := physical.book
  unfold reserve cost
  clear physical
  omega

private theorem decodeMod {n I c k delta x t : Nat} (inverse : (I*delta)%n=1)
    (offset : (I*c+k)%n=0) (given : (delta*x+c)%n=t) : x%n=(I*t+k)%n := by
  have left : (I*(delta*x+c)+k)%n=x%n := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.add_mod ((I*delta)*x) (I*c+k),
      Nat.mul_mod (I*delta) x,inverse,offset,Nat.one_mul,Nat.add_zero]
    simp only [Nat.mod_mod]
  have small : t%n=t := by rw [←given,Nat.mod_mod]
  have product : (I*t)%n=((I%n)*t)%n := by rw [Nat.mul_mod I t,small]
  rw [←left,Nat.add_mod (I*(delta*x+c)) k,Nat.mul_mod I (delta*x+c),given,
    ←product,←Nat.add_mod (I*t) k]

private theorem runningResidue {x : Nat} (allowed : 2^23∣reserve x) : x%8388608=4780267 := by
  have given : (588665*x+16234477)%8388608=0 := Nat.mod_eq_zero_of_dvd allowed
  have inv : ((5603017:Nat)*588665)%8388608=1 := by decide
  have off : ((5603017:Nat)*16234477+4780267)%8388608=0 := by decide
  have result := decodeMod (n:=8388608) (I:=5603017) (k:=4780267)
    (delta:=588665) (c:=16234477) (x:=x) (t:=0) inv off given
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.reduceMod] using result

private theorem lateResidue {x : Nat} (guard : reserve x%16777216=12582912) : x%16777216=585963 := by
  have inv : ((5603017:Nat)*588665)%16777216=1 := by decide
  have off : ((5603017:Nat)*16234477+4780267)%16777216=0 := by decide
  have result := decodeMod (n:=16777216) (I:=5603017) (k:=4780267)
    (delta:=588665) (c:=16234477) (x:=x) (t:=12582912) inv off guard
  simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] using result

/-- The divisibility condition constructs a physical copy of M. -/
theorem takeM {x : Nat} (allowed : 2^23∣reserve x) : ∃ y, Segment x y 14 22 cost := by
  have residue := runningResidue allowed
  have split : 4780267+8388608*(x/8388608)=x := by
    simpa only [residue] using (Nat.mod_add_div x 8388608)
  let y := 5451175+9565938*(x/8388608)
  have book : 4194304*y=4782969*x+16234477 := by dsimp only [y]; clear allowed residue; omega
  have xp : 0<x := by clear allowed book; omega
  have xo : x%2=1 := by clear allowed book residue; omega
  have yp : 0<y := by dsimp only [y]; omega
  have yo : y%2=1 := by dsimp only [y]; clear allowed book split residue xp xo yp; omega
  exact ⟨y,compile_word letters xp xo yp yo (by simp [ValWord,letters,cost]) book⟩

/-- Exact physical repetitions, with the original integer additive cost. -/
inductive RepeatM : Nat → Nat → Nat → Nat → Prop where
  | nil (x : Nat) : RepeatM x 0 x 0
  | push {x y z q B : Nat} :
      Segment x y 14 22 cost → RepeatM y q z B →
        RepeatM x (q+1) z (3^(14*q)*cost+2^22*B)

theorem repeatBook {x y q B : Nat} (physical : RepeatM x q y B) :
    Segment x y (14*q) (22*q) B := by
  induction physical with
  | nil x => exact ⟨A2Header.Physical.refl x, by simp⟩
  | @push x y z q B step tail ih =>
    have r : 14+14*q=14*(q+1) := by omega
    have s : 22+22*q=22*(q+1) := by omega
    simpa only [r,s] using compose step ih

theorem repeatReserve {x y q B : Nat} (physical : RepeatM x q y B) :
    2^(22*q)*reserve y=3^(14*q)*reserve x := by
  induction physical with
  | nil x => simp
  | @push x y z q B step tail ih =>
    calc
      2^(22*(q+1))*reserve z=2^22*(2^(22*q)*reserve z) := by
        rw [show 22*(q+1)=22+22*q by omega,Nat.pow_add]; ac_rfl
      _ = 3^(14*q)*(2^22*reserve y) := by rw [ih]; ac_rfl
      _ = 3^(14*(q+1))*reserve x := by
        rw [shiftOne step,show 14*(q+1)=14*q+14 by omega,Nat.pow_add]; ac_rfl

private theorem cancelPowers {u k r : Nat} (h : 2^k∣3^r*u) : 2^k∣u := by
  have prime : Nat.gcd (2^k) (3^r)=1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 2 3=1)
  have result := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  rw [prime,Nat.one_mul] at result
  exact result

private theorem evenReserve {x : Nat} (odd : x%2=1) : 2∣reserve x := by
  unfold reserve cost
  exact ⟨(588665*x+16234477)/2,by omega⟩

/-- The exact calendar, including physical realization in the reverse
    direction. A fixed starting integer supplies a finite dyadic reserve. -/
theorem exactCalendar (q : Nat) {x : Nat} (odd : x%2=1) :
    (∃ y B, RepeatM x q y B) ↔ 2^(22*q+1)∣reserve x := by
  constructor
  · rintro ⟨y,B,run⟩
    have book := repeatReserve run
    have physical := (repeatBook run).physical
    have yo : y%2=1 := by
      rw [←A2Header.physical_endpoint physical]
      exact orbit_odd x odd _
    obtain ⟨z,even⟩ := evenReserve yo
    apply cancelPowers (r:=14*q)
    refine ⟨z,?_⟩
    rw [←book,even,Nat.pow_succ]; ac_rfl
  · induction q generalizing x with
    | zero => intro _; exact ⟨x,0,RepeatM.nil x⟩
    | succ q ih =>
      intro admitted
      have first : 2^23∣reserve x :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 23≤22*(q+1)+1)) admitted
      obtain ⟨y,step⟩ := takeM first
      have yo : y%2=1 := by
        rw [←A2Header.physical_endpoint step.physical]
        exact orbit_odd x odd _
      obtain ⟨v,hv⟩ := admitted
      have tail : 2^(22*q+1)∣reserve y := by
        refine ⟨4782969*v,?_⟩
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4194304)
        rw [shiftOne step,hv,show 22*(q+1)+1=22+(22*q+1) by omega,Nat.pow_add]
        change 4782969*(4194304*2^(22*q+1)*v)=4194304*(2^(22*q+1)*(4782969*v))
        ac_rfl
      obtain ⟨z,B,run⟩ := ih yo tail
      exact ⟨z,_,RepeatM.push step run⟩

private theorem maximalCalendarAux {x : Nat} (start : 2∣reserve x) (q : Nat)
    (out : ¬2^(22*q+1)∣reserve x) :
    ∃ k, (2^(22*k+1)∣reserve x) ∧ ¬2^(22*(k+1)+1)∣reserve x := by
  induction q with
  | zero => exact False.elim (out start)
  | succ q ih =>
    by_cases earlier : 2^(22*q+1)∣reserve x
    · exact ⟨q,earlier,out⟩
    · exact ih earlier

/-- At every admitted fixed checkpoint the run reaches a first rupture.
    The endpoint still carries the original book. -/
theorem maximalPeriod {N x j S B : Nat} (odd : x%2=1) (origin : Segment N x j S B) :
    ∃ q y C, RepeatM x q y C ∧ ¬2^23∣reserve y ∧
      Segment N y (j+14*q) (S+22*q) (3^(14*q)*B+2^S*C) := by
  have pos : 0<reserve x := by unfold reserve cost; omega
  have out : ¬2^(22*reserve x+1)∣reserve x := by
    intro h
    have small := Nat.le_of_dvd pos h
    have large : reserve x<2^(22*reserve x+1) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.not_lt_of_ge small) large
  obtain ⟨q,dvd,bad⟩ := maximalCalendarAux (evenReserve odd) (reserve x) out
  obtain ⟨y,C,run⟩ := (exactCalendar q odd).mpr dvd
  refine ⟨q,y,C,run,?_,compose origin (repeatBook run)⟩
  intro next
  have transfer := repeatReserve run
  obtain ⟨v,hv⟩ := next
  apply bad
  apply cancelPowers (r:=14*q)
  refine ⟨v,?_⟩
  rw [←transfer,hv,show 22*(q+1)+1=22*q+23 by omega,Nat.pow_add]
  ac_rfl

/-- At the latest rupture the first thirteen physical returns agree
    with M, while the last valuation is three. -/
theorem latestRupture {x : Nat} (guard : reserve x%16777216=12582912) :
    ∃ y, y<x ∧ y%9=5 ∧ Segment x y 14 23 cost := by
  have residue := lateResidue guard
  have split : 585963+16777216*(x/16777216)=x := by
    simpa only [residue] using (Nat.mod_add_div x 16777216)
  let y := 334103+9565938*(x/16777216)
  have book : 8388608*y=4782969*x+16234477 := by dsimp only [y]; clear residue guard; omega
  have xp : 0<x := by omega
  have xo : x%2=1 := by clear guard book; omega
  have yp : 0<y := by dsimp only [y]; omega
  have yo : y%2=1 := by dsimp only [y]; clear guard residue split book xp xo yp; omega
  have drop : y<x := by clear guard residue; omega
  have phase : y%9=5 := by clear guard residue split xp xo yp yo drop; omega
  exact ⟨y,drop,phase,compile_word lateLetters xp xo yp yo (by simp [ValWord,lateLetters,cost]) book⟩

private theorem resetAffine {A P D C x y u : Nat} (delta : A=D+P) (positive : 0<P)
    (book : (2*P)*y=A*x+C) (atBoundary : D*x+C=P*u) : 2*(D*y+C)=A*u+C := by
  have shift : P*(2*(D*y+C))=A*(D*x+C)+P*C := by
    have constant : D*C+(2*P)*C=A*C+P*C := by
      rw [delta,Nat.add_mul,Nat.two_mul,Nat.add_mul]
      ac_rfl
    calc
      _ = D*((2*P)*y)+(2*P)*C := by simp only [Nat.mul_add]; ac_rfl
      _ = D*(A*x+C)+(2*P)*C := by rw [book]
      _ = A*(D*x)+(D*C+(2*P)*C) := by simp only [Nat.mul_add]; ac_rfl
      _ = A*(D*x)+(A*C+P*C) := by rw [constant]
      _ = _ := by simp only [Nat.mul_add,Nat.add_assoc]
  apply Nat.eq_of_mul_eq_mul_left positive
  calc
    _ = A*(D*x+C)+P*C := shift
    _ = _ := by rw [atBoundary,Nat.mul_add]; ac_rfl

/-- Unlike a full copy of M, the latest rupture changes the homogeneous
    reserve. The new numerator determines its fresh dyadic divisibility. -/
theorem lateReserveReset {x y u : Nat} (atBoundary : reserve x=4194304*u)
    (edge : Segment x y 14 23 cost) : 2*reserve y=4782969*u+16234477 := by
  have book : (2*4194304)*y=4782969*x+16234477 := edge.book
  exact resetAffine (by decide : (4782969:Nat)=588665+4194304) (by decide) book atBoundary

theorem lateDivisibility {x y u k : Nat} (atBoundary : reserve x=4194304*u)
    (edge : Segment x y 14 23 cost) :
    (2^k∣reserve y) ↔ 2^(k+1)∣4782969*u+16234477 := by
  rw [←lateReserveReset atBoundary edge,Nat.pow_succ]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    rw [hv]
    ac_rfl
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat))
    rw [hv]
    ac_rfl

/-- The extra constant 28 bounds the positive shift of the expanding block. -/
theorem shiftedHeight {x y q B : Nat} (physical : RepeatM x q y B) :
    4194304^q*(y+28)≤4782969^q*(x+28) := by
  induction physical with
  | nil x => simp
  | @push x y z q B edge tail ih =>
    have localBook : 4194304*y=4782969*x+16234477 := edge.book
    have bound : 4194304*(y+28)≤4782969*(x+28) := by clear edge tail ih; omega
    calc
      4194304^(q+1)*(z+28)=4194304*(4194304^q*(z+28)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ 4194304*(4782969^q*(y+28)) := Nat.mul_le_mul_left _ ih
      _ = 4782969^q*(4194304*(y+28)) := by ac_rfl
      _ ≤ 4782969^q*(4782969*(x+28)) := Nat.mul_le_mul_left _ bound
      _ = 4782969^(q+1)*(x+28) := by rw [Nat.pow_succ]; ac_rfl

theorem periodScore (q : Nat) : 5*(22*q)+2*q=8*(14*q) := by omega

private theorem paidPowers (l : Nat) : 3^l*4782969^(2*l)≤4^l*4194304^(2*l) := by
  rw [Nat.pow_mul 4782969 2, Nat.pow_mul 4194304 2,←Nat.mul_pow,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide : 3*4782969^2≤4*4194304^2) _

private theorem coverRepeats {W X q l f : Nat} (quota : q≤2*l)
    (bound : (f*4194304^q)*X≤4782969^q*(W+28)) :
    f*(3^l*X)≤4^l*(W+28) := by
  let k := 2*l-q
  have count : q+k=2*l := by dsimp only [k]; omega
  have p : 4194304^q*4194304^k=4194304^(2*l) := by rw [←Nat.pow_add,count]
  have a : 4782969^q*4782969^k=4782969^(2*l) := by rw [←Nat.pow_add,count]
  have factor : 4194304^k≤4782969^k := Nat.pow_le_pow_left (by decide) _
  have pad : (f*4194304^(2*l))*X≤4782969^(2*l)*(W+28) := by
    calc
      _ = ((f*4194304^q)*X)*4194304^k := by rw [←p]; ac_rfl
      _ ≤ (4782969^q*(W+28))*4194304^k := Nat.mul_le_mul_right _ bound
      _ ≤ (4782969^q*(W+28))*4782969^k := Nat.mul_le_mul_left _ factor
      _ = _ := by rw [←a]; ac_rfl
  have multiplied : 4194304^(2*l)*(f*(3^l*X)) ≤ 4194304^(2*l)*(4^l*(W+28)) := by
    calc
      _ = 3^l*((f*4194304^(2*l))*X) := by ac_rfl
      _ ≤ 3^l*(4782969^(2*l)*(W+28)) := Nat.mul_le_mul_left _ pad
      _ = (3^l*4782969^(2*l))*(W+28) := by ac_rfl
      _ ≤ (4^l*4194304^(2*l))*(W+28) := Nat.mul_le_mul_right _ (paidPowers l)
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left multiplied (Nat.pow_pos (by decide))

private theorem dosePrice {W X Z l e f : Nat} (paid : f*(3^l*X)≤4^l*(W+28))
    (book : 4^(l+e)*Z=3^(l+e)*X+(4^(l+e)-3^(l+e))) :
    (f*4^e)*Z≤3^e*(W+28)+f*4^e := by
  have upper : 4^(l+e)*Z≤3^(l+e)*X+4^(l+e) := by
    rw [book]; exact Nat.add_le_add_left (Nat.sub_le _ _) _
  have scaled : 4^l*((f*4^e)*Z)≤4^l*(3^e*(W+28)+f*4^e) := by
    calc
      _ = f*(4^(l+e)*Z) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ f*(3^(l+e)*X+4^(l+e)) := Nat.mul_le_mul_left _ upper
      _ = 3^e*(f*(3^l*X))+f*4^(l+e) := by simp only [Nat.pow_add,Nat.mul_add]; ac_rfl
      _ ≤ 3^e*(4^l*(W+28))+f*4^(l+e) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ paid) _
      _ = _ := by simp only [Nat.pow_add,Nat.mul_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left scaled (Nat.pow_pos (by decide))

private theorem lateHeight {W X R q C a : Nat} (physical : RepeatM W q X C)
    (rupture : Segment X R 14 (20+a) cost) (strong : 3≤a) :
    (2*4194304^(q+1))*R≤4782969^(q+1)*(W+28) := by
  have pow : 8388608≤2^(20+a) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 23≤20+a)
  have scale := Nat.mul_le_mul_right R pow
  rw [rupture.book] at scale
  have small : 8388608*R≤4782969*(X+28) := by
    clear physical rupture strong pow
    change 8388608*R≤4782969*X+16234477 at scale
    rw [Nat.mul_add]
    omega
  calc
    (2*4194304^(q+1))*R = 4194304^q*(8388608*R) := by
      rw [Nat.pow_succ]; change (2*(4194304^q*4194304))*R = 4194304^q*((2*4194304)*R)
      ac_rfl
    _ ≤ 4194304^q*(4782969*(X+28)) := Nat.mul_le_mul_left _ small
    _ = 4782969*(4194304^q*(X+28)) := by ac_rfl
    _ ≤ 4782969*(4782969^q*(W+28)) := Nat.mul_le_mul_left _ (shiftedHeight physical)
    _ = 4782969^(q+1)*(W+28) := by rw [Nat.pow_succ]; ac_rfl

private theorem lastDosePhase {x n : Nat} (positive : 0<n) (run : Twos x n) :
    orbit x n%3=1 := by
  have last := run (n-1) (by omega)
  rw [show n-1+1=n by omega] at last
  omega

/-- After a late rupture, additional doses repay at one dose per two
    copies of M plus a fixed margin. The final valuation stays free. -/
theorem lateReenter {N Y W X R q C a l j S B : Nat}
    (large : 505≤N) (yLow : 15*N<2*Y) (yHigh : Y<8*N) (high : W<15*N)
    (origin : Segment N W j S B) (physical : RepeatM W q X C)
    (rupture : Segment X R 14 (20+a) cost) (strong : 3≤a) (quota : q+1≤2*l)
    (run : Twos R (l+2)) : Progress N Y := by
  have book := A2LongDosePhysicalWordBridge.twos_ledger_of_word run
  rw [TwosCompression.power_conversion] at book
  have bound := dosePrice (coverRepeats quota (lateHeight physical rupture strong)) book
  change 32*orbit R (l+2)≤9*(W+28)+32 at bound
  have room : orbit R (l+2)<5*N := by
    clear yLow yHigh origin physical rupture strong quota run book
    omega
  have bits : 0<R ∧ R%2=1 := by
    rw [←A2Header.physical_endpoint rupture.physical]
    exact ⟨step_pos _,step_odd _⟩
  have full := compose (compose (compose origin (repeatBook physical)) rupture)
    (A2LongDosePhysicalWordBridge.twos_segment_of_word bits.1 bits.2 run)
  exact consumePhaseOne (by omega) yLow yHigh room (orbit_pos R bits.1 _) (orbit_odd R bits.2 _)
    (lastDosePhase (by omega) run) full

/-- A longer run pays directly, even when the negative block occurred
    arbitrarily many times. -/
theorem lateDescend {N W X R q C a l j S B : Nat}
    (large : 505≤N) (high : W<15*N) (origin : Segment N W j S B)
    (physical : RepeatM W q X C) (rupture : Segment X R 14 (20+a) cost)
    (strong : 3≤a) (quota : q+1≤2*l) (run : Twos R (l+8)) :
    A2CertifiedLanding.Descended N := by
  have book := A2LongDosePhysicalWordBridge.twos_ledger_of_word run
  rw [TwosCompression.power_conversion] at book
  have bound := dosePrice (coverRepeats quota (lateHeight physical rupture strong)) book
  change 131072*orbit R (l+8)≤6561*(W+28)+131072 at bound
  have below : orbit R (l+8)<N := by
    clear origin physical rupture strong quota run book
    omega
  have bits : 0<R ∧ R%2=1 := by
    rw [←A2Header.physical_endpoint rupture.physical]
    exact ⟨step_pos _,step_odd _⟩
  have full := compose (compose (compose origin (repeatBook physical)) rupture)
    (A2LongDosePhysicalWordBridge.twos_segment_of_word bits.1 bits.2 run)
  exact ⟨_,_,_,_,orbit_pos R bits.1 _,orbit_odd R bits.2 _,below,full⟩

private theorem companionOffset {A P x y u v C D : Nat}
    (first : 2*x=9*u+271) (last : 2*y=9*v+271)
    (original : P*y=A*x+C) (source : P*v=A*u+D) : 9*D+271*P=271*A+2*C := by
  have track : P*(9*v+271)=A*(9*u+271)+2*C := by
    rw [←last,←first]
    calc
      _ = 2*(P*y) := by ac_rfl
      _ = 2*(A*x+C) := by rw [original]
      _ = _ := by simp only [Nat.mul_add]; ac_rfl
  have common : 9*(A*u)+(9*D+271*P)=9*(A*u)+(271*A+2*C) := by
    calc
      _ = 9*(A*u+D)+271*P := by simp only [Nat.mul_add,Nat.add_assoc]
      _ = P*(9*v+271) := by rw [←source,Nat.mul_add]; ac_rfl
      _ = _ := by rw [track,Nat.mul_add]; ac_rfl
  exact Nat.add_left_cancel common

/-- The relation returned by the paid companion at the latest rupture
    cannot be transported unchanged through another M with the same clocks. -/
theorem noUnchangedCompanion {x y u v D : Nat} (first : 2*x=9*u+271) (last : 2*y=9*v+271)
    (original : Segment x y 14 22 cost) (source : Segment u v 14 22 D) : False := by
  have xBook : 4194304*y=4782969*x+16234477 := original.book
  have uBook : 4194304*v=4782969*u+D := source.book
  have price := companionOffset first last xBook uBook
  simp only [Nat.reduceMul,Nat.reduceAdd] at price
  clear original source first last xBook uBook
  omega

end CollatzCharacterBridge.Front4bNegativePeriod
