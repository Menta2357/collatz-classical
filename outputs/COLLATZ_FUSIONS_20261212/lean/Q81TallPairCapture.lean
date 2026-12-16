import Q81OverflowTwo
import P5D1Structure

namespace CollatzCharacterBridge.Q81TallPairCapture

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def pairEnd (r h : Nat) : Nat := 4*9^r*h-7
def exitCost (r : Nat) : Nat := 3*(7*(9^r-8^r))+2^(3*r)

private theorem expSplit (r a : Nat) : 2^(3*r+a)=8^r*2^a := by
  rw [Nat.pow_add,Nat.pow_mul]

private theorem scaleHeight {Z Q r a h : Nat}
    (start : Z+7=2^(3*r+2)*h) (hLive : 9≤h)
    (out : Segment (pairEnd r h) Q 1 a 1) :
    2^(3*r+a)*Q+20*8^r=3*9^r*(Z+7) := by
  have power : 1≤9^r := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have pos := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 4 power)
  have shifted : pairEnd r h+7=4*9^r*h := by
    dsimp only [pairEnd]
    omega
  have whole : 8^r*(pairEnd r h+7)=9^r*(Z+7) := by
    rw [shifted,start,expSplit r 2]
    change 8^r*(4*9^r*h)=9^r*((8^r*4)*h)
    ac_rfl
  have exit : 2^a*Q=3*pairEnd r h+1 := out.book
  have combined : 2^a*Q+20=3*(pairEnd r h+7) := by omega
  calc
    _ = 8^r*(2^a*Q+20) := by rw [expSplit,Nat.mul_add]; ac_rfl
    _ = 3*(8^r*(pairEnd r h+7)) := by rw [combined]; ac_rfl
    _ = _ := by rw [whole,Nat.mul_assoc]

/-- A comparison on the total physical book leaves the terminal above
the old pivot and below the one-step source price. -/
private theorem window {N X Z Q D P E : Nat} (large : 2048≤N)
    (xCap : 6*X<7*N) (zLow : 17*N<2*Z) (zCap : Z<9*N)
    (dPos : 0<D) (charge : D*Q+E=3*P*(Z+7)) (chargeCap : E≤D)
    (slopeLow : 3*D≤64*P) (slopeCap : 512*P<27*D) :
    X<Q ∧ 2*Q<3*N := by
  have scaledLowBook : D*(9*(Z+7))≤D*(64*(Q+1)) := calc
    _ = (3*D)*(3*(Z+7)) := by
      change D*((3*3)*(Z+7))=(3*D)*(3*(Z+7))
      ac_rfl
    _ ≤ (64*P)*(3*(Z+7)) := Nat.mul_le_mul_right _ slopeLow
    _ = 64*(3*P*(Z+7)) := by ac_rfl
    _ = 64*(D*Q+E) := by rw [charge]
    _ ≤ 64*(D*Q+D) := Nat.mul_le_mul_left _ (Nat.add_le_add_left chargeCap _)
    _ = _ := by simp only [Nat.mul_add,Nat.mul_one]; ac_rfl
  have scaledLow : 9*(Z+7)≤64*(Q+1) := Nat.le_of_mul_le_mul_left scaledLowBook dPos
  have scaledCap : 512*Q<81*(Z+7) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      _ = 512*(D*Q) := by ac_rfl
      _ ≤ 512*(D*Q+E) := Nat.mul_le_mul_left _ (by omega)
      _ = (512*P)*(3*(Z+7)) := by rw [charge]; ac_rfl
      _ < (27*D)*(3*(Z+7)) := Nat.mul_lt_mul_of_pos_right slopeCap (by omega)
      _ = _ := by
        change (27*D)*(3*(Z+7))=D*((27*3)*(Z+7))
        ac_rfl
  clear charge chargeCap slopeLow slopeCap
  omega

private theorem powTwoOdd {a : Nat} (odd : a%2=1) : 2^a%3=2 := by
  have shape : a=2*(a/2)+1 := by omega
  have power : 2^a=(2^2)^(a/2)*2 := by
    calc
      _ = 2^(2*(a/2)+1) := congrArg (fun n : Nat => 2^n) shape
      _ = _ := by rw [Nat.pow_add,Nat.pow_mul,Nat.pow_one]
  rw [power,Nat.mul_mod,Nat.pow_mod]
  simp only [Nat.reducePow,Nat.reduceMod,Nat.one_pow,Nat.one_mul]

theorem paidExit {N X Z Q j S B r h a : Nat}
    (large : 2048≤N) (xCap : 6*X<7*N)
    (zLow : 17*N<2*Z) (zCap : Z<9*N)
    (history : Segment N Z j S B)
    (start : Z+7=2^(3*r+2)*h) (hLive : 9≤h) (hOdd : h%2=1)
    (actual : Segment (pairEnd r h) Q 1 a 1) (strong : 5≤a) (odd : a%2=1)
    (slopeLow : 3*2^(3*r+a)≤64*9^r) (slopeCap : 512*9^r<27*2^(3*r+a)) :
    let w := (2*Q-1)/3
    pairEnd r h%16≠9 ∧ X<Q ∧ 2*Q<3*N ∧ 0<w ∧ w%2=1 ∧ w<N ∧
      Segment Z Q (2*r+1) (3*r+a) (exitCost r) ∧
      Segment N Q (j+(2*r+1)) (S+(3*r+a)) (3^(2*r+1)*B+2^S*exitCost r) ∧
      Segment w Q 1 1 1 ∧ A2CertifiedLanding.PaidMeeting N := by
  let w := (2*Q-1)/3
  have pair : Segment Z (pairEnd r h) (2*r) (3*r) (7*(9^r-8^r)) := by
    have raw := P5D1Structure.negative_pair_segment r 1 h hLive
    have src : 2^(3*r+1+1)*h-7=Z := by
      rw [show 3*r+1+1=3*r+2 by omega,←start]
      omega
    simpa only [src,pairEnd,Nat.reduceAdd,Nat.reducePow] using raw
  have tail : Segment Z Q (2*r+1) (3*r+a) (exitCost r) := by
    simpa only [exitCost,Nat.pow_one,Nat.mul_one] using compose pair actual
  have fromN := compose history tail
  have charge := scaleHeight start hLive actual
  have chargeCap : 20*8^r≤2^(3*r+a) := by
    have abase : 32≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
    rw [expSplit]
    simpa only [Nat.mul_comm 20 (8^r)] using
      Nat.mul_le_mul_left (8^r) (show 20≤2^a by omega)
  obtain ⟨qHigh,qCap⟩ :=
    window large xCap zLow zCap (Nat.pow_pos (by decide)) charge chargeCap slopeLow slopeCap
  have qOdd : Q%2=1 := by
    rw [←A2Header.physical_endpoint actual.physical]
    exact step_odd _
  have exponent : 2^a%3=2 := powTwoOdd odd
  have exactQ : 2^a*Q=3*pairEnd r h+1 := actual.book
  have qPhase : Q%3=2 := by
    have modBook := congrArg (fun n : Nat => n%3) exactQ
    dsimp only at modBook
    rw [Nat.mul_mod (2^a) Q 3,exponent,Nat.add_mod (3*pairEnd r h) 1 3,
      Nat.mul_mod 3 (pairEnd r h) 3] at modBook
    simp only [Nat.reduceMod,Nat.zero_mul,Nat.zero_add] at modBook
    omega
  have wBook : 2*Q=3*w+1 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wn : w<N := by omega
  have source : Segment w Q 1 1 1 :=
    compile_word [1] wp wo (by omega) qOdd (by simp [ValWord]) wBook
  have power : 1≤9^r := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have pos := Nat.mul_le_mul_right h (Nat.mul_le_mul_left 4 power)
  have shifted : pairEnd r h+7=2^(1+1)*(9^r*h) := by
    dsimp only [pairEnd]
    change 4*9^r*h-7+7=4*(9^r*h)
    rw [←Nat.mul_assoc]
    omega
  have shiftedOdd : (9^r*h)%2=1 := by
    rw [Nat.mul_mod,Nat.pow_mod,hOdd]
    simp only [Nat.reduceMod,Nat.one_pow,Nat.mul_one]
  have maximal : pairEnd r h%16≠9 :=
    P5D1Structure.no_more_pair (c:=1) (by decide) shiftedOdd shifted
  exact ⟨maximal,qHigh,qCap,wp,wo,wn,tail,fromN,source,
    ⟨w,Q,_,_,_,_,_,_,wp,wo,wn,by omega,qOdd,fromN,source⟩⟩

/-- An infinite physical subfamily pays beyond the original pivot
after first overflowing and executing four pairs (2,1). -/
theorem firstOverflowPaidFive {t : Nat} (residue : t%2097152=777586) :
    let N := Front4bRowC7.seed t
    let X := Front4bQ81C7Next.X t
    let Z := orbit X 5
    ∃ h Q w, (∀ i<5, orbit X i<6*N) ∧ 6*N≤Z ∧ Z<9*N ∧
      Segment X Z 5 5 211 ∧ Z+7=2^14*h ∧ Segment (pairEnd 4 h) Q 1 5 1 ∧
      pairEnd 4 h%16≠9 ∧ X<Q ∧ 2*Q<3*N ∧
      0<w ∧ w%2=1 ∧ w<N ∧
      Segment Z Q 9 17 (exitCost 4) ∧
      Segment N Q 81 128 (3^9*(3^5*Front4bQ81C7Next.B67+2^106*211)+2^111*exitCost 4) ∧
      Segment w Q 1 1 1 ∧ A2CertifiedLanding.PaidMeeting N := by
  let N := Front4bRowC7.seed t
  let X := Front4bQ81C7Next.X t
  let Z := orbit X 5
  obtain ⟨floor,nx,cap,phase,origin⟩ := Front4bQ81C7Next.pivotHistory t
  have large : 2048≤N := floor
  have above : N<X := nx
  have width : 6*X<7*N := cap
  have xPos : 0<X := by omega
  have xOdd : X%2=1 := by omega
  have low : 9*N<8*X := by
    have old : 2^106*X=3^67*N+Front4bQ81C7Next.B67 := origin.book
    simp only [Nat.reducePow] at old
    omega
  have xPhase : X%8388608=5624767 := by
    rw [show X=Front4bQ81C7Next.X t by rfl,Front4bQ81C7Next.xAffine t]
    omega
  let z := (X+1)/64
  have zeq : 2^(5+1)*z-1=X := by dsimp only [z]; omega
  have zPos : 0<z := by dsimp only [z]; omega
  have ones := (FixedSourceRun.ones_prefix 5 z zPos).2
  rw [zeq] at ones
  have lead (i : Nat) (live : i≤5) :
      Segment X (orbit X i) i i (3^i-2^i) :=
    A2HalfAdaptive.ones_segment X i xPos xOdd (fun j hj => ones j (by omega))
  have before (i : Nat) (live : i<5) : orbit X i<6*N := by
    have book := (lead i (by omega)).book
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with h|h|h|h|h <;> subst i <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at book <;> omega
  have toZ : Segment X Z 5 5 211 := lead 5 (by decide)
  have bookZ : 32*Z=243*X+211 := toZ.book
  have firstHigh : 6*N≤Z := by omega
  have highZ : 17*N<2*Z := by omega
  have capZ : Z<9*N := by omega
  have zPhase : Z%262144=245753 := by omega
  let h := (Z+7)/16384
  have start : Z+7=2^(3*4+2)*h := by dsimp only [h]; omega
  have hOdd : h%2=1 := by dsimp only [h]; omega
  have hLive : 9≤h := by dsimp only [h]; omega
  have hPhase : h%16=15 := by dsimp only [h]; omega
  let W := pairEnd 4 h
  have wPhase : W%64=53 := by
    dsimp only [W,pairEnd]
    simp only [Nat.reducePow,Nat.reduceMul]
    omega
  let Q := (3*W+1)/32
  have edgeBook : 32*Q=3*W+1 := by dsimp only [Q]; omega
  have qOdd : Q%2=1 := by dsimp only [Q]; omega
  have qPos : 0<Q := by dsimp only [Q]; omega
  have edge : Segment W Q 1 5 1 :=
    compile_word [5] (by omega) (by omega) qPos qOdd (by simp [ValWord]) edgeBook
  have histZ : Segment N Z 72 111 (3^5*Front4bQ81C7Next.B67+2^106*211) :=
    compose origin toZ
  obtain ⟨maximal,abQ,capQ,auxPos,auxOdd,auxLow,localBook,absoluteBook,source,paid⟩ :=
    paidExit large width highZ capZ histZ start hLive hOdd edge (by decide) (by decide)
      (by decide) (by decide)
  exact ⟨h,Q,_,before,firstHigh,capZ,toZ,start,edge,maximal,abQ,capQ,auxPos,auxOdd,auxLow,
    localBook,absoluteBook,source,paid⟩

end CollatzCharacterBridge.Q81TallPairCapture
