import Front4bSecondMRupture

namespace CollatzCharacterBridge.Front4bQ6SecondTerminal

open StagedCylinder (Segment compose)
open A2Header (physical_endpoint)
open A2CertifiedLanding (Descended PaidMeeting)
open A2SecondSwitchWordCompiler (compile_word ValWord)
open Front4bNegativePeriod (RepeatM cost repeatBook)
open Front4bSecondMRupture (p a0 doubleHeight)

set_option maxHeartbeats 900000
set_option maxRecDepth 16000

private theorem powTwoMod {e period r modulus : Nat} (phase : e%period=r)
    (cycle : 2^period%modulus=1) (wide : 1<modulus) : 2^e%modulus=2^r%modulus := by
  have shape := Nat.mod_add_div e period
  rw [phase,Nat.add_comm] at shape
  have expand : 2^e=(2^period)^(e/period)*2^r := by
    calc
      2^e=2^(period*(e/period)+r) := congrArg (fun x : Nat => 2^x) shape.symm
      _=(2^period)^(e/period)*2^r := by rw [Nat.pow_add,Nat.pow_mul]
  rw [expand,Nat.mul_mod,Nat.pow_mod,cycle,Nat.one_pow,Nat.mod_eq_of_lt wide,Nat.one_mul,Nat.mod_mod]

private theorem lastPhase {Y R : Nat} (late : Segment Y R 14 23 cost) : R%27=5 := by
  have b : 8388608*R=4782969*Y+16234477 := late.book
  have phase := congrArg (fun x : Nat => x%27) b
  change (8388608*R)%27=(4782969*Y+16234477)%27 at phase
  rw [Nat.mul_mod 8388608,Nat.add_mod,Nat.mul_mod 4782969] at phase
  simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_mod,Nat.zero_add] at phase
  omega

private theorem q6History {N W X R Y U j S B C D r : Nat}
    (origin : Segment N W j S B) (firstRun : RepeatM W 6 X C)
    (firstBreak : Segment X R 14 23 cost) (secondRun : RepeatM R r Y D)
    (secondBreak : Segment Y U 14 23 cost) :
    Segment N U (j+14*(r+8)) (S+(22*(r+8)+2))
      (3^(14*(r+1))*(3^98*B+2^S*(3^14*C+2^132*cost))+
        2^(S+155)*(3^14*D+2^(22*r)*cost)) := by
  have first : Segment W R 98 155 (3^14*C+2^132*cost) := compose (repeatBook firstRun) firstBreak
  have second : Segment R U (14*(r+1)) (22*r+23) (3^14*D+2^(22*r)*cost) := by
    simpa only [Nat.mul_add,Nat.mul_one] using compose (repeatBook secondRun) secondBreak
  have rounds : j+98+14*(r+1)=j+14*(r+8) := by omega
  have divisions : S+155+(22*r+23)=S+(22*(r+8)+2) := by omega
  simpa only [rounds,divisions] using compose (compose origin first) second

/-- A physical (2,a) at the second late rupture admits a five-return mixed
source in the indicated ternary phase. The price uses the original N. -/
theorem mixedTail {N Y U Q j S B a : Nat} (origin : Segment N U j S B)
    (late : Segment Y U 14 23 cost) (tail : Segment U Q 2 (a+2) 7)
    (phase : a%162=11) (price : 64*Q<243*N+251) :
    ∃ w, w=(64*Q-251)/243 ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Q (j+2) (S+(a+2)) (9*B+2^S*7) ∧ Segment w Q 5 6 251 ∧ PaidMeeting N := by
  have uPhase := lastPhase late
  have shifted : (a+2)%162=13 := by omega
  have powPhase : 2^(a+2)%243=173 := by
    have phasePow := powTwoMod shifted (by decide : (2:Nat)^162%243=1) (by decide)
    exact phasePow
  have edge : 2^(a+2)*Q=9*U+7 := tail.book
  have rem : (9*U+7)%243=52 := by omega
  have eq := congrArg (fun x : Nat => x%243) edge
  change (2^(a+2)*Q)%243=(9*U+7)%243 at eq
  rw [Nat.mul_mod (2^(a+2)),powPhase,rem] at eq
  have residue : Q%243=152 := by omega
  have congr : (64*Q)%243=8 := by omega
  have positivePrice : 251<64*Q := by omega
  let w := (64*Q-251)/243
  have sourceBook : 64*Q=243*w+251 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<N := by omega
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  have source : Segment w Q 5 6 251 :=
    compile_word [1,1,2,1,1] wp wo bits.1 bits.2 (by simp [ValWord]) sourceBook
  have shared := compose origin tail
  exact ⟨w,rfl,wp,wo,wl,shared,source,
    ⟨w,Q,_,_,_,_,_,_,wp,wo,wl,bits.1,bits.2,shared,source⟩⟩

private theorem smallerPower {t T c k : Nat} (bound : t≤T) (large : c*a0^T≤k*p^T) :
    c*a0^t≤k*p^t := by
  have split : t+(T-t)=T := by omega
  have pad := Nat.pow_le_pow_left (show p≤a0 by decide) (T-t)
  have pos : 0<p^(T-t) := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    c*a0^t*p^(T-t) ≤ c*a0^t*a0^(T-t) := Nat.mul_le_mul_left _ pad
    _ = c*a0^T := by rw [Nat.mul_assoc,←Nat.pow_add,split]
    _ ≤ k*p^T := large
    _ = k*p^t*p^(T-t) := by rw [Nat.mul_assoc,←Nat.pow_add,split]

private theorem cheapOdd {N Q j S B : Nat} (origin : Segment N Q j S B)
    (qp : 0<Q) (qo : Q%2=1) (phase : Q%3=2) (price : 2*Q<3*N+1) :
    PaidMeeting N := by
  let w := (2*Q-1)/3
  have book : 2*Q=3*w+1 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<N := by omega
  have source : Segment w Q 1 1 1 :=
    compile_word [1] wp wo qp qo (by simp [ValWord]) book
  exact ⟨w,Q,_,_,_,_,_,_,wp,wo,wl,qp,qo,origin,source⟩

private theorem q6TailWeight {W X R Y U Q C D r e K : Nat}
    (firstRun : RepeatM W 6 X C) (firstBreak : Segment X R 14 23 cost)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y U 14 23 cost)
    (tail : Segment U Q 2 e K) (small : K<63) :
    ((4*p^(r+8))*2^e)*Q < 9*(a0^(r+8)*(W+112)) := by
  have physical : 2^e*Q=9*U+K := tail.book
  have t : 6+r+2=r+8 := by omega
  have height : (4*p^(r+8))*(U+7)≤a0^(r+8)*(W+112) := by
    simpa only [t] using doubleHeight firstRun firstBreak (show 3≤(3:Nat) by decide)
      secondRun secondBreak (show 3≤(3:Nat) by decide)
  have pos : 0<4*p^(r+8) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  calc
    ((4*p^(r+8))*2^e)*Q = (4*p^(r+8))*(9*U+K) := by rw [Nat.mul_assoc,physical]
    _ < (4*p^(r+8))*(9*(U+7)) := Nat.mul_lt_mul_of_pos_left (by omega) pos
    _ = 9*((4*p^(r+8))*(U+7)) := by ac_rfl
    _ ≤ 9*(a0^(r+8)*(W+112)) := Nat.mul_le_mul_left _ height

/-- Adaptive price after the physical (4,a), with both rupture discounts.
An odd a exposes a one-return source; the stronger threshold descends
regardless of the parity of a. -/
theorem adaptiveTail {N W X R Y U Q j S B C D r a : Nat}
    (large : 505≤N) (wide : 2*W<29*N) (origin : Segment N W j S B)
    (firstRun : RepeatM W 6 X C) (firstBreak : Segment X R 14 23 cost)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y U 14 23 cost)
    (tail : Segment U Q 2 (4+a) 19)
    (funded : 135*a0^(r+8)≤(4*p^(r+8))*2^(4+a) ∨
      (a%2=1 ∧ 90*a0^(r+8)≤(4*p^(r+8))*2^(4+a))) : Descended N ∨ PaidMeeting N := by
  have branch := compose (q6History origin firstRun firstBreak secondRun secondBreak) tail
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  have up : W+112<15*N := by omega
  have physical : 2^(4+a)*Q=9*U+19 := tail.book
  let F := (4*p^(r+8))*2^(4+a)
  have total : F*Q < (135*a0^(r+8))*N := by
    calc
      F*Q < 9*(a0^(r+8)*(W+112)) :=
        q6TailWeight firstRun firstBreak secondRun secondBreak tail (by decide)
      _ < 9*(a0^(r+8)*(15*N)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left up (Nat.pow_pos (by decide))) (by decide)
      _ = (135*a0^(r+8))*N := by change _=(9*15*a0^(r+8))*N; ac_rfl
  rcases funded with direct|⟨oddA,capture⟩
  · have below := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le total (Nat.mul_le_mul_right N direct))
    exact Or.inl ⟨Q,_,_,_,bits.1,bits.2,below,branch⟩
  · have phase := powTwoMod (show (4+a)%2=1 by omega)
        (by decide : (2:Nat)^2%3=1) (by decide)
    have rhs : (9*U+19)%3=1 := by omega
    have eq := congrArg (fun n : Nat => n%3) physical
    change (2^(4+a)*Q)%3=(9*U+19)%3 at eq
    rw [Nat.mul_mod (2^(4+a)),phase,rhs] at eq
    simp only [Nat.reducePow,Nat.reduceMod] at eq
    have phaseQ : Q%3=2 := by omega
    have twice := Nat.mul_lt_mul_of_pos_left total (show 0<(2:Nat) by decide)
    have thrice := Nat.mul_le_mul_right (3*N) capture
    have upper : F*(2*Q)<F*(3*N) := by
      calc
        F*(2*Q)=2*(F*Q) := by ac_rfl
        _ < 2*((135*a0^(r+8))*N) := twice
        _ = (90*a0^(r+8))*(3*N) := by
          change 2*((135*a0^(r+8))*N)=(90*a0^(r+8))*(3*N)
          rw [show (135:Nat)=45*3 by decide,show (90:Nat)=2*45 by decide]
          ac_rfl
        _ ≤ F*(3*N) := thrice
    have affordable : 2*Q<3*N+1 := by have h := Nat.lt_of_mul_lt_mul_left upper; omega
    exact Or.inr (cheapOdd branch bits.1 bits.2 phaseQ affordable)

/-- A uniform first slice of the adaptive price, including q=6,r=26. -/
theorem shortTail {N W X R Y U Q j S B C D r a : Nat}
    (large : 505≤N) (wide : 2*W<29*N) (origin : Segment N W j S B)
    (firstRun : RepeatM W 6 X C) (firstBreak : Segment X R 14 23 cost)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y U 14 23 cost)
    (tail : Segment U Q 2 (4+a) 19) (count : r≤26) (strong : 7≤a) : Descended N ∨ PaidMeeting N := by
  apply adaptiveTail large wide origin firstRun firstBreak secondRun secondBreak tail
  have small : r+8≤34 := by omega
  by_cases more : 8≤a
  · left
    have bound := smallerPower small (by decide : 135*a0^34≤(4*2^12)*p^34)
    have power := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 12≤4+a by omega)
    calc
      _ ≤ (4*2^12)*p^(r+8) := bound
      _ ≤ (4*2^(4+a))*p^(r+8) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 power)
      _ = _ := by ac_rfl
  · right
    have fixed : a=7 := by omega
    have bound := smallerPower small (by decide : 90*a0^34≤(4*2^11)*p^34)
    refine ⟨by omega,?_⟩
    rw [fixed,show (4+7:Nat)=11 by decide]
    exact Nat.le_trans bound (by apply Nat.le_of_eq; ac_rfl)

/-- Every physical (2,11) in the indicated slice has the mixed source,
including the high meetings at r=42 and r=43. -/
theorem mixedTailEleven {N W X R Y U Q j S B C D r : Nat}
    (large : 505≤N) (wide : 2*W<29*N) (origin : Segment N W j S B)
    (firstRun : RepeatM W 6 X C) (firstBreak : Segment X R 14 23 cost)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y U 14 23 cost)
    (tail : Segment U Q 2 13 7) (count : r≤43) : PaidMeeting N := by
  let F := (4*p^(r+8))*8192
  have up : W+112<15*N := by omega
  have scaled := q6TailWeight firstRun firstBreak secondRun secondBreak tail (by decide)
  have short : r+8≤51 := by omega
  have limit := smallerPower short (by decide : (64*135)*a0^51≤(243*4*8192)*p^51)
  have upper : F*(64*Q)<F*(243*N) := by
    calc
      F*(64*Q)=64*(F*Q) := by ac_rfl
      _ < 64*(9*(a0^(r+8)*(W+112))) := Nat.mul_lt_mul_of_pos_left scaled (by decide)
      _ ≤ 64*(9*(a0^(r+8)*(15*N))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt up)))
      _ = ((64*135)*a0^(r+8))*N := by change _=((64*9*15)*a0^(r+8))*N; ac_rfl
      _ ≤ ((243*4*8192)*p^(r+8))*N := Nat.mul_le_mul_right _ limit
      _ = F*(243*N) := by dsimp only [F]; ac_rfl
  have paid := Nat.lt_of_mul_lt_mul_left upper
  obtain ⟨_,_,_,_,_,_,_,meet⟩ := mixedTail
    (q6History origin firstRun firstBreak secondRun secondBreak) secondBreak (a:=11)
    tail (by decide) (by omega)
  exact meet

/-- The valuation-five tail can use two consecutive ones as its source.
The source has its own book and does not reset the price origin. -/
theorem twoOnesAtFive {N W X R Y U Q j S B C D r : Nat}
    (large : 505≤N) (wide : 2*W<29*N) (origin : Segment N W j S B)
    (firstRun : RepeatM W 6 X C) (firstBreak : Segment X R 14 23 cost)
    (secondRun : RepeatM R r Y D) (secondBreak : Segment Y U 14 23 cost)
    (tail : Segment U Q 2 9 19) (count : r≤19) : PaidMeeting N := by
  let F := (4*p^(r+8))*512
  have up : 4*(W+112)<59*N := by omega
  have scaled := q6TailWeight firstRun firstBreak secondRun secondBreak tail (by decide)
  have short : r+8≤27 := by omega
  have limit := smallerPower short (by decide : 59*a0^27≤(4*512)*p^27)
  have upper : F*(4*Q)<F*(9*N) := by
    calc
      F*(4*Q)=4*(F*Q) := by ac_rfl
      _ < 4*(9*(a0^(r+8)*(W+112))) := Nat.mul_lt_mul_of_pos_left scaled (by decide)
      _ = 9*(a0^(r+8)*(4*(W+112))) := by ac_rfl
      _ ≤ 9*(a0^(r+8)*(59*N)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt up))
      _ = (59*a0^(r+8))*(9*N) := by ac_rfl
      _ ≤ ((4*512)*p^(r+8))*(9*N) := Nat.mul_le_mul_right _ limit
      _ = F*(9*N) := by dsimp only [F]; ac_rfl
  have paid := Nat.lt_of_mul_lt_mul_left upper
  have physical : 512*Q=9*U+19 := tail.book
  have phase : Q%9=8 := by omega
  let w := (4*Q-5)/9
  have book : 4*Q=9*w+5 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<N := by omega
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←physical_endpoint tail.physical,show (2:Nat)=1+1 by decide]
    exact ⟨step_pos _,step_odd _⟩
  have source : Segment w Q 2 2 5 :=
    compile_word [1,1] wp wo bits.1 bits.2 (by simp [ValWord]) book
  have whole := compose (q6History origin firstRun firstBreak secondRun secondBreak) tail
  exact ⟨w,Q,_,_,_,_,_,_,wp,wo,wl,bits.1,bits.2,whole,source⟩

/-- A source with a run of ones and a last valuation at least five
must meet this ternary divisor to pay at the second rupture itself. -/
theorem purePrefixRequiresDivisor {N Y U V w k a : Nat} (high : 8*N<U)
    (late : Segment Y U 14 23 cost) (paid : w<N)
    (ones : Segment w V k k (3^k-2^k)) (final : Segment V U 1 a 1) (strong : 5≤a) :
    11≤k ∧ (3^12:Nat)∣2^a*cost+2^24 := by
  have less : 2^k≤3^k := Nat.pow_le_pow_left (by decide) _
  have book : 2^k*V=3^k*w+(3^k-2^k) := ones.book
  have shift : 2^k*(V+1)=3^k*(w+1) := by
    rw [Nat.mul_add,book,Nat.mul_one,Nat.add_assoc,Nat.sub_add_cancel less,Nat.mul_add,Nat.mul_one]
  have edge : 2^a*U=3*V+1 := final.book
  have invoice : 2^k*(2^a*U+2)=3^(k+1)*(w+1) := by
    calc
      _ = 2^k*(3*(V+1)) := by rw [edge]; exact congrArg (fun x : Nat => 2^k*x) (by omega)
      _ = 3*(2^k*(V+1)) := by ac_rfl
      _ = 3^(k+1)*(w+1) := by rw [shift,Nat.pow_succ]; ac_rfl
  have depth : 11≤k := by
    by_cases enough : 11≤k
    · exact enough
    exfalso
    have small : k<11 := by omega
    have finite : ∀ i : Fin 11, 3^(i.val+1)≤256*2^i.val := by decide
    have cap := finite ⟨k,small⟩
    have factor : 32≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
    have gt : 256*N<2^a*U+2 := by
      calc
        _ = 32*(8*N) := by omega
        _ < 32*U := Nat.mul_lt_mul_of_pos_left high (by decide)
        _ ≤ 2^a*U+2 := Nat.le_trans (Nat.mul_le_mul_right U factor) (by omega)
    have lo := Nat.mul_lt_mul_of_pos_left gt (show 0<2^k from Nat.pow_pos (by decide))
    have hi := Nat.mul_le_mul_left (3^(k+1)) (show w+1≤N by omega)
    rw [←invoice] at hi
    have back : 2^k*(2^a*U+2)≤2^k*(256*N) := by
      calc
        _ ≤ 3^(k+1)*N := hi
        _ ≤ (256*2^k)*N := Nat.mul_le_mul_right _ cap
        _ = _ := by ac_rfl
    exact (Nat.not_lt_of_ge back) lo
  refine ⟨depth,?_⟩
  have modPow : (3^12:Nat)∣3^(k+1) := Nat.pow_dvd_pow 3 (by omega)
  have joint : (3^12:Nat)∣2^k*(2^a*U+2) := by
    rw [invoice]
    exact Nat.dvd_trans modPow (Nat.dvd_mul_right _ _)
  have prime : Nat.gcd (3^12) (2^k)=1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 3 2=1)
  have cancel := Nat.dvd_gcd_mul_iff_dvd_mul.mpr joint
  rw [prime,Nat.one_mul] at cancel
  obtain ⟨z,zBook⟩ := cancel
  have together : (3^12:Nat)∣2^23*(2^a*U+2) :=
    ⟨2^23*z,by rw [zBook]; ac_rfl⟩
  have lateBook : 2^23*U=3^14*Y+cost := late.book
  have rewrite : 2^23*(2^a*U+2)=(2^a*3^14)*Y+(2^a*cost+2^24) := by
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (2^23) (2^a),Nat.mul_assoc,lateBook,Nat.mul_add]
    rw [show (2:Nat)^23*2=2^24 by decide]
    simp only [Nat.mul_assoc,Nat.add_assoc]
  rw [rewrite] at together
  have block : (3^12:Nat)∣(2^a*3^14)*Y := by
    rw [Nat.mul_comm (2^a) (3^14),Nat.mul_assoc]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by decide : 12≤14)) (Nat.dvd_mul_right _ _)
  exact (Nat.dvd_add_iff_right block).mpr together

/-- In particular, valuation five cannot pay at the second late rupture
with a pure prefix of ones. -/
theorem noPureFive {N Y U V w k : Nat} (high : 8*N<U)
    (late : Segment Y U 14 23 cost) (paid : w<N)
    (ones : Segment w V k k (3^k-2^k)) (final : Segment V U 1 5 1) : False :=
  (by decide : ¬ (3^12:Nat)∣2^5*cost+2^24)
    (purePrefixRequiresDivisor high late paid ones final (by decide)).2

end CollatzCharacterBridge.Front4bQ6SecondTerminal
