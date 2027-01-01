import Front4bQ6OnesEight
import Front4bMLateCapture

namespace CollatzCharacterBridge.Front4bClockActivation

open StagedCylinder (Segment compose)
open A2Header (Physical physical_endpoint)
open A2CertifiedLanding (Descended PaidMeeting)
open Front4bMLateCapture (bankSum)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 512

/-- The two real clocks give a conservative credit, with the strict
per-return slack debited at two fixed integer scales. -/
def credit (j S : Nat) : Nat := 5*S+j/14+j/392

private theorem chainLe {a b c d X Y Z : Nat} (first : a*Y≤b*Z) (second : c*X≤d*Y) :
    (a*c)*X≤(b*d)*Z := by
  calc
    _ = a*(c*X) := by ac_rfl
    _ ≤ a*(d*Y) := Nat.mul_le_mul_left _ second
    _ = d*(a*Y) := by ac_rfl
    _ ≤ d*(b*Z) := Nat.mul_le_mul_left _ first
    _ = _ := by ac_rfl

private theorem edgeClock {x y a : Nat} (above : 2048≤x) (edge : 3*x+1=2^a*y) :
    (2^(5*a)*20)*y^5≤(2^8*19)*x^5 := by
  have localBound : 2048*(2^a*y)≤6145*x := by rw [←edge]; omega
  have raised := Nat.pow_le_pow_left localBound 5
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2048:Nat)^5 by decide)
  calc
    2048^5*((2^(5*a)*20)*y^5) = 20*((2048*(2^a*y))^5) := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm a 5]; ac_rfl
    _ ≤ 20*((6145*x)^5) := Nat.mul_le_mul_left _ raised
    _ = (20*6145^5)*x^5 := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (19*2^8*2048^5)*x^5 :=
      Nat.mul_le_mul_right _ (by decide : (20:Nat)*6145^5≤19*2^8*2048^5)
    _ = 2048^5*((2^8*19)*x^5) := by ac_rfl

private theorem physicalClock {W X j S : Nat} (path : Physical W j S X)
    (safe : ∀ i, i<j → 2048≤orbit W i) :
    (2^(5*S)*20^j)*X^5≤(2^(8*j)*19^j)*W^5 := by
  induction path with
  | refl _ => simp
  | @edge x a y _ _ _ _ _ edge =>
    have above : 2048≤x := safe 0 (by decide)
    exact edgeClock above edge
  | @append x y z k s l t head tail ihHead ihTail =>
    have f := ihHead (fun i hi => safe i (by omega))
    have g := ihTail (fun i hi => by
      rw [←physical_endpoint head,←orbit_add]
      exact safe (k+i) (by omega))
    have all := chainLe f g
    simp only [Nat.mul_add,Nat.pow_add]
    calc
      _ = ((2^(5*s)*20^k)*(2^(5*t)*20^l))*z^5 := by ac_rfl
      _ ≤ ((2^(8*k)*19^k)*(2^(8*l)*19^l))*x^5 := all
      _ = _ := by ac_rfl

private theorem roundedCredit (j : Nat) :
    2^(j/14+j/392)*19^j≤20^j := by
  let u := j/392
  let v := j%392/14
  let r := j%392%14
  have grouped : j=392*u+14*v+r := by dsimp only [u,v,r]; omega
  have count : j/14+j/392=29*u+v := by dsimp only [u,v]; omega
  have batch : (2:Nat)^29*19^392≤20^392 := by decide
  have block : 2*19^14≤(20:Nat)^14 := by decide
  calc
    2^(j/14+j/392)*19^j = (2^29*19^392)^u*(2*19^14)^v*19^r := by
      rw [count, congrArg (fun x : Nat => (19:Nat)^x) grouped]
      simp only [Nat.pow_add,Nat.pow_mul,Nat.mul_pow]
      ac_rfl
    _ ≤ (20^392)^u*(20^14)^v*20^r := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left batch _) (Nat.pow_le_pow_left block _))
      (Nat.pow_le_pow_left (by decide) _)
    _ = 20^j := by
      rw [←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,←grouped]

/-- This comparison applies to any physical itinerary. The premise
checks the actual states before the endpoint, not a particular alphabet. -/
theorem adjustedHeight {W X j S B : Nat} (path : Segment W X j S B)
    (safe : ∀ i, i<j → 2048≤orbit W i) :
    2^credit j S*X^5≤2^(8*j)*W^5 := by
  have clock := physicalClock path.physical safe
  have rounded := roundedCredit j
  apply Nat.le_of_mul_le_mul_left _ (show 0<19^j from Nat.pow_pos (by decide))
  calc
    19^j*(2^credit j S*X^5) = (2^(5*S)*X^5)*(2^(j/14+j/392)*19^j) := by
      unfold credit
      rw [show 5*S+j/14+j/392=5*S+(j/14+j/392) by omega,Nat.pow_add]; ac_rfl
    _ ≤ (2^(5*S)*X^5)*20^j := Nat.mul_le_mul_left _ rounded
    _ = (2^(5*S)*20^j)*X^5 := by ac_rfl
    _ ≤ (2^(8*j)*19^j)*W^5 := clock
    _ = 19^j*(2^(8*j)*W^5) := by ac_rfl

private theorem excessHeight {W X j S B e : Nat} (path : Segment W X j S B)
    (safe : ∀ i, i<j → 2048≤orbit W i) (funded : 8*j+e≤credit j S) :
    2^e*X^5≤W^5 := by
  have grew := Nat.mul_le_mul_right (X^5)
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) funded)
  have scaled := Nat.le_trans grew (adjustedHeight path safe)
  rw [Nat.pow_add,Nat.mul_assoc] at scaled
  exact Nat.le_of_mul_le_mul_left scaled (show 0<2^(8*j) from Nat.pow_pos (by decide))

private theorem width {N W X R e : Nat} (high : W<15*N)
    (bound : 2^e*X^5≤W^5) (rate : 15^5≤2^e*R^5) : X<R*N := by
  by_cases inside : X<R*N
  · exact inside
  exfalso
  have tooHigh : (R*N)^5≤X^5 := Nat.pow_le_pow_left (by omega) _
  have upper : W^5<(15*N)^5 := Nat.pow_lt_pow_left high (by decide)
  have r : (15*N)^5≤2^e*(R*N)^5 := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ rate
  exact (Nat.not_lt_of_ge (Nat.le_trans r
    (Nat.le_trans (Nat.mul_le_mul_left _ tooHigh) bound))) upper

private theorem orbitBook (W : Nat) (wp : 0<W) (wo : W%2=1) (i : Nat) :
    ∃ S B, Segment W (orbit W i) i S B := by
  induction i with
  | zero => exact ⟨0,0,⟨Physical.refl _,by simp [orbit]⟩⟩
  | succ i ih =>
    obtain ⟨S,B,prior⟩ := ih
    let X := orbit W i
    have xp : 0<X := orbit_pos W wp i
    have xo : X%2=1 := orbit_odd W wo i
    obtain ⟨a,ha,edge⟩ := P5R3S5.actual_step_factor X xo
    have tail := P5R3S5.step_segment X a xp xo ha edge
    have combined := compose prior tail
    have align : orbit W (i+1)=step X := by rw [orbit_add]; rfl
    exact ⟨_,_,align.symm ▸ combined⟩

private theorem safeOrDescent {N W j S B k : Nat} (large : 2048≤N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B) :
    Descended N ∨ (∀ i, i<k → 2048≤orbit W i) := by
  classical
  by_cases safe : ∀ i, i<k → N≤orbit W i
  · exact Or.inr (fun i hi => Nat.le_trans large (safe i hi))
  · have existsPast : ∃ i, i<k ∧ orbit W i<N := by
      obtain ⟨i,hi⟩ := Classical.not_forall.mp safe
      refine ⟨i,?_,?_⟩
      · by_cases less : i<k
        · exact less
        · exact False.elim (hi (fun h => False.elim (less h)))
      · by_cases above : N≤orbit W i
        · exact False.elim (hi (fun _ => above))
        · omega
    obtain ⟨i,_,hit⟩ := existsPast
    obtain ⟨R,C,path⟩ := orbitBook W wp wo i
    exact Or.inl ⟨orbit W i,j+i,S+R,3^i*B+2^S*C,orbit_pos W wp i,orbit_odd W wo i,hit,
      compose origin path⟩

/-- At the twenty-point threshold either an earlier return already
descended, or the reported endpoint descends. Both keep the original book. -/
theorem observeDescent {N W X j S B k R C : Nat} (large : 2048≤N) (high : W<15*N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X k R C) (funded : 8*k+20≤credit k R) : Descended N := by
  rcases safeOrDescent (k:=k) large wp wo origin with already|safe
  · exact already
  have amount := excessHeight path safe funded
  have below := width high amount (by decide : 15^5≤(2:Nat)^20*1^5)
  have xp : 0<X := (physical_endpoint path.physical) ▸ orbit_pos W wp k
  have xo : X%2=1 := (physical_endpoint path.physical) ▸ orbit_odd W wo k
  exact ⟨X,_,_,_,xp,xo,by omega,compose origin path⟩

/-- The twelve-point threshold uses an existing consumer in every phase. -/
theorem observeUnderThree {N W Y X j S B k R C : Nat} (large : 2048≤N) (high : W<15*N)
    (pivot : 3*N≤Y) (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X k R C) (funded : 8*k+12≤credit k R) : Front4bB8Weak.Outcome N Y := by
  rcases safeOrDescent (k:=k) large wp wo origin with already|safe
  · exact Or.inl (Or.inl already)
  have amount := excessHeight path safe funded
  have below := width high amount (by decide : 15^5≤(2:Nat)^12*3^5)
  have xp : 0<X := (physical_endpoint path.physical) ▸ orbit_pos W wp k
  have xo : X%2=1 := (physical_endpoint path.physical) ▸ orbit_odd W wo k
  exact Front4bB8Weak.consumeUnderThree (by omega) (by omega) below xp xo (compose origin path)

/-- Eight points suffice at a real last dose, which supplies the phase
that the historical wide consumer requires. -/
theorem observePhaseOne {N W Y X Z j S B k R C : Nat} (large : 2048≤N) (high : W<15*N)
    (yLow : 15*N<2*Y) (yHigh : Y<8*N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X k R C) (dose : Segment X Z 1 2 1)
    (funded : 8*(k+1)+8≤credit (k+1) (R+2)) : Front4bWideOverrun.Progress N Y := by
  have tail := compose path dose
  rcases safeOrDescent (k:=k+1) large wp wo origin with already|safe
  · exact Or.inl (Or.inl (Or.inl already))
  have amount := excessHeight tail safe funded
  have below := width high amount (by decide : 15^5≤(2:Nat)^8*5^5)
  have zp : 0<Z := (physical_endpoint tail.physical) ▸ orbit_pos W wp (k+1)
  have zo : Z%2=1 := (physical_endpoint tail.physical) ▸ orbit_odd W wo (k+1)
  have edge : 4*Z=3*X+1 := dose.book
  exact Front4bWideOverrun.consumePhaseOne (by omega) yLow yHigh below zp zo (by omega)
    (compose origin tail)

/-- A fixed deficit bounds the endpoint at every such cut, unless the
physical history already supplies a descent. -/
theorem boundedDebtHeight {N W X j S B k R C debt : Nat} (large : 2048≤N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X k R C) (capped : 8*k≤credit k R+debt) :
    Descended N ∨ X^5≤2^debt*W^5 := by
  rcases safeOrDescent (k:=k) large wp wo origin with already|safe
  · exact Or.inl already
  have monotone := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) capped
  have forced : 2^(8*k)*X^5≤2^(8*k)*(2^debt*W^5) := by
    calc
      _ ≤ 2^(credit k R+debt)*X^5 := Nat.mul_le_mul_right _ monotone
      _ = 2^debt*(2^credit k R*X^5) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ 2^debt*(2^(8*k)*W^5) := Nat.mul_le_mul_left _ (adjustedHeight path safe)
      _ = _ := by ac_rfl
  exact Or.inr (Nat.le_of_mul_le_mul_left forced (show 0<2^(8*k) from Nat.pow_pos (by decide)))

theorem bankCredit (m l : Nat) :
    credit (14*(m+l)) (22*(m+l)+l)+m=
      8*(14*(m+l))+4*l+(m+l)/28 := by
  unfold credit
  omega

/-- Any order of M and its exact late rupture has these local clocks.
The conclusion uses the original N and does not assume periodicity. -/
theorem balancedBanksDescend {N W X j S B m l C : Nat} (large : 2048≤N) (high : W<15*N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X (14*(m+l)) (22*(m+l)+l) C)
    (funded : m+20≤4*l+(m+l)/28) : Descended N := by
  have book := bankCredit m l
  exact observeDescent large high wp wo origin path (by omega)

/-- A prefix containing at least one late break per five complete
banks, for at least 560 complete banks, forces descent. -/
theorem denseBreaksDescend {N W X j S B m l C : Nat} (large : 2048≤N) (high : W<15*N)
    (wp : 0<W) (wo : W%2=1) (origin : Segment N W j S B)
    (path : Segment W X (14*(m+l)) (22*(m+l)+l) C)
    (coverage : m≤4*l) (length : 560≤m+l) : Descended N :=
  balancedBanksDescend large high wp wo origin path (by omega)

/-- A different terminal after a priced late rupture pays with two
source ones at valuation five or descends at a stronger valuation. -/
theorem lateOneTwoPaid {N R Q j S B a : Nat} (large : 505≤N) (price : R<16*N+251)
    (history : Segment N R j S B) (tail : Segment R Q 3 (3+a) 23)
    (strong : 5≤a) : A2FirstCrossingFusion.Paid N := by
  have current : 2^(3+a)*Q=27*R+23 := tail.book
  have bits : 0<Q ∧ Q%2=1 := by
    rw [←physical_endpoint tail.physical,show (3:Nat)=2+1 by decide,orbit_add]
    exact ⟨step_pos _,step_odd _⟩
  have main := compose history tail
  by_cases higher : 6≤a
  · have upper := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (show 9≤3+a by omega))
    change 512*Q≤2^(3+a)*Q at upper
    rw [current] at upper
    exact Or.inl ⟨Q,_,_,_,bits.1,bits.2,by omega,main⟩
  have exactA : a=5 := by omega
  rw [exactA] at current
  change 256*Q=27*R+23 at current
  have phase : Q%9=8 := by omega
  let w := (4*Q-5)/9
  have book : 4*Q=9*w+5 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have actualPrice : w<N := by omega
  have source : Segment w Q 2 2 5 :=
    A2SecondSwitchWordCompiler.compile_word [1,1] wp wo bits.1 bits.2
      (by simp [A2SecondSwitchWordCompiler.ValWord]) book
  exact Or.inr ⟨w,Q,_,_,_,_,_,_,wp,wo,actualPrice,bits.1,bits.2,main,source⟩

private theorem priceAfterFive {N W X R A P C : Nat} (positive : 0<A^6)
    (wide : 2*W<29*N) (edge : (2*P)*R=A*X+C)
    (fromW : P^5*(X+28)≤A^5*(W+28)) (small : C≤A*28)
    (rate : 29*A^6≤64*P^6) (offset : 56*A^6≤1004*P^6) : R<16*N+251 := by
  have cap : (2*P)*R≤A*(X+28) := by
    rw [edge,Nat.mul_add]
    exact Nat.add_le_add_left small _
  have radius : (2*P^6)*R≤A^6*(W+28) := by
    calc
      _ = P^5*((2*P)*R) := by rw [show (6:Nat)=5+1 by decide,Nat.pow_succ]; ac_rfl
      _ ≤ P^5*(A*(X+28)) := Nat.mul_le_mul_left _ cap
      _ = A*(P^5*(X+28)) := by ac_rfl
      _ ≤ A*(A^5*(W+28)) := Nat.mul_le_mul_left _ fromW
      _ = (A^5*A)*(W+28) := by ac_rfl
      _ = _ := congrArg (fun x : Nat => x*(W+28)) (Nat.pow_succ A 5).symm
  have priceBook : (4*P^6)*R<(4*P^6)*(16*N+251) := by
    calc
      _ = 2*((2*P^6)*R) := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
      _ ≤ 2*(A^6*(W+28)) := Nat.mul_le_mul_left _ radius
      _ = A^6*(2*(W+28)) := by ac_rfl
      _ < A^6*(29*N+56) := Nat.mul_lt_mul_of_pos_left (by omega) positive
      _ = (29*A^6)*N+56*A^6 := by rw [Nat.mul_add]; ac_rfl
      _ ≤ (64*P^6)*N+1004*P^6 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ rate) offset
      _ = ((4*16)*P^6)*N+(4*251)*P^6 := rfl
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  exact Nat.lt_of_mul_lt_mul_left priceBook

/-- In the M^5 L test case the earlier seed itself supplies the price. -/
theorem fiveLateOneTwo {N W X R Q j S B C a : Nat} (large : 505≤N)
    (wide : 2*W<29*N) (origin : Segment N W j S B)
    (run : Front4bNegativePeriod.RepeatM W 5 X C) (rupture : Segment X R 14 23 16234477)
    (tail : Segment R Q 3 (3+a) 23) (strong : 5≤a) : A2FirstCrossingFusion.Paid N := by
  have edge : (2*4194304)*R=4782969*X+16234477 := rupture.book
  have price := priceAfterFive (by decide : 0<(4782969:Nat)^6) wide edge
    (Front4bNegativePeriod.shiftedHeight run) (by decide) (by decide) (by decide)
  exact lateOneTwoPaid large price
    (compose (compose origin (Front4bNegativePeriod.repeatBook run)) rupture) tail strong

/-- Combine the clock threshold and the existing transported capture
at the level of physical guards and shared history. -/
theorem settleOnGuard {N W j S B : Nat} (large : 2048≤N) (low : 14*N<W) (high : W<15*N)
    (odd : W%2=1) (origin : Segment N W j S B)
    (guard :
      (∃ X k R C, Segment W X k R C ∧ 8*k+20≤credit k R) ∨
      (∃ X R Q q a, 7≤a ∧ W%32=11 ∧
        Segment W X (14*q) (22*q) (16234477*bankSum q) ∧
        Segment X R 14 23 16234477 ∧ Segment R Q 2 (4+a) 19) ∨
      (∃ R Q j' S' B' a, 5≤a ∧ R<16*N+251 ∧ Segment N R j' S' B' ∧
        Segment R Q 3 (3+a) 23)) :
    A2FirstCrossingFusion.Paid N := by
  rcases guard with ⟨X,k,R,C,path,amount⟩|⟨X,R,Q,q,a,strong,phase,bank,rupture,last⟩|
    ⟨R,Q,j',S',B',a,strong,price,prior,last⟩
  · exact Or.inl (observeDescent large high (by omega) odd origin path amount)
  · obtain ⟨_,_,_,_,_,_,_,meeting⟩ :=
      Front4bMLateCapture.capture (by omega : 32≤N) low high phase origin bank rupture last strong
    exact Or.inr meeting
  · exact lateOneTwoPaid (by omega) price prior last strong

end CollatzCharacterBridge.Front4bClockActivation
