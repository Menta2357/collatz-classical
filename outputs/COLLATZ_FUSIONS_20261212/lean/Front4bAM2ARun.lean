import A2PairFiveHigh
import Front4bAM2RowZero

namespace CollatzCharacterBridge.Front4bAM2ARun

open A2Header (physical_endpoint)
open A2PairFiveHigh (pairStart pairEnd pairCost pair_segment)
open A2CertifiedLanding (PaidMeeting Descended)
open A2SecondSwitchWordCompiler (compile_word total)
open StagedCylinder (Segment compose)

private theorem endpointBits {x y j S B : Nat} (history : Segment x y j S B) (live : 0<j) :
    0<y ∧ y%2=1 := by
  rw [←physical_endpoint history.physical,show j=(j-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

private theorem startLarge {s u : Nat} (count : 1≤s) (positive : 0<u) : 5<2^(3*s+1)*u := by
  have power : (16:Nat)≤2^(3*s+1) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 4≤3*s+1)
  have scaled := Nat.mul_le_mul_right u power
  omega

private theorem endShift {s u : Nat} (count : 1≤s) (positive : 0<u) :
    pairEnd s u+5=2*3^(2*s)*u := by
  have power : (9:Nat)≤3^(2*s) := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (by omega : 2≤2*s)
  have scaled := Nat.mul_le_mul_right u power
  unfold pairEnd
  simp only [Nat.mul_assoc]
  exact Nat.sub_add_cancel (by omega)

/-- A physical run of A pairs with its exact shifted coordinate. -/
theorem pairsFromReserve {Z s u : Nat} (count : 1≤s) (positive : 0<u)
    (reserve : Z+5=2^(3*s+1)*u) :
    Segment Z (pairEnd s u) (2*s) (3*s) (pairCost s) ∧
      pairEnd s u+5=2*3^(2*s)*u := by
  have base : pairStart s u=Z := by unfold pairStart; omega
  have path := pair_segment s u positive (startLarge count positive)
  rw [base] at path
  exact ⟨path,endShift count positive⟩

private theorem fiveTail {V Q a : Nat} (vp : 0<V) (vo : V%2=1) (qp : 0<Q) (qo : Q%2=1)
    (second : 0<a) (book : 2^(5+a)*Q=9*V+35) : Segment V Q 2 (5+a) 35 :=
  compile_word [5,a] vp vo qp qo (by intro n hn; simp at hn; omega) book

def adaptiveSource (s v : Nat) : Nat := 2^(2*s+3)*v-1

theorem adaptivePrice {N Z s v : Nat} (large : 4831≤N) (count : 2≤s) (positive : 0<v)
    (reserve : Z+5=3*2^(3*s+1)*v) (height : 2*Z<5*N) :
    0<adaptiveSource s v ∧ (adaptiveSource s v)%2=1 ∧ adaptiveSource s v<N ∧
      3*2^s*(adaptiveSource s v+1)=4*(Z+5) := by
  have live : 0<2^(2*s+2)*v := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have even : 2^(2*s+3)*v=2*(2^(2*s+2)*v) := by
    rw [show 2*s+3=(2*s+2)+1 by omega,Nat.pow_succ]
    ac_rfl
  have initial : adaptiveSource s v+1=2^(2*s+3)*v :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) positive)
  have powers : (2:Nat)^s*2^(2*s+3)=4*2^(3*s+1) := by
    rw [←Nat.pow_add,show s+(2*s+3)=(3*s+1)+2 by omega,Nat.pow_add]
    exact Nat.mul_comm _ _
  have balance : 3*2^s*(adaptiveSource s v+1)=4*(Z+5) := by
    rw [initial,reserve]
    calc
      _ = 3*(2^s*2^(2*s+3))*v := by ac_rfl
      _ = _ := by rw [powers]; ac_rfl
  have scale : 12≤3*2^s := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) count)
  have price := Nat.mul_le_mul_right (adaptiveSource s v+1) scale
  rw [balance] at price
  exact ⟨by omega,by omega,by omega,balance⟩

/-- The original follows A^s then the supplied physical (3,4,b) book. The
    paid source follows 2*s+2 ones, then the exact word (5,b+2). -/
theorem adaptiveMeeting {N Z Q j S B s v b : Nat} (large : 4831≤N) (count : 2≤s)
    (positive : 0<v) (reserve : Z+5=3*2^(3*s+1)*v) (height : 2*Z<5*N)
    (origin : Segment N Z j S B) (rupture : Segment (pairEnd s (3*v)) Q 3 (7+b) 161) :
    let p := 2*s+2
    let w := adaptiveSource s v
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N Q ((j+2*s)+3) ((S+3*s)+(7+b))
        (27*(3^(2*s)*B+2^S*pairCost s)+2^(S+3*s)*161) ∧
      Segment w Q (p+2) (p+(7+b)) (9*(3^p-2^p)+2^p*35) ∧ PaidMeeting N := by
  dsimp only
  let E := pairEnd s (3*v)
  let V := 3*E+14
  let w := adaptiveSource s v
  have scaled : Z+5=2^(3*s+1)*(3*v) := by rw [reserve]; ac_rfl
  obtain ⟨pairs,shifted⟩ := pairsFromReserve (by omega : 1≤s) (by omega : 0<3*v) scaled
  obtain ⟨wp,wo,below,_⟩ := adaptivePrice large count positive reserve height
  have wOnes : orbit w (2*s+2)=2*3^(2*s+2)*v-1 ∧ FixedSourceRun.Ones w (2*s+2) :=
    FixedSourceRun.ones_prefix (2*s+2) v positive
  have shifted' : E+5=6*(3^(2*s)*v) := by
    rw [shifted]
    change 2*3^(2*s)*(3*v)=(2*3)*(3^(2*s)*v)
    ac_rfl
  have cut : 2*3^(2*s+2)*v-1=V := by
    rw [Nat.pow_add]
    change 2*(3^(2*s)*9)*v-1=3*E+14
    have factor : 2*(3^(2*s)*9)*v=(2*9)*(3^(2*s)*v) := by ac_rfl
    rw [factor]
    omega
  have first := A2HalfAdaptive.ones_segment w (2*s+2) wp wo wOnes.2
  rw [wOnes.1,cut] at first
  obtain ⟨vp,vo⟩ := endpointBits first (by omega)
  obtain ⟨qp,qo⟩ := endpointBits rupture (by decide)
  have book : 2^(5+(b+2))*Q=9*V+35 := by
    rw [show 5+(b+2)=7+b by omega,rupture.book]
    change 27*E+161=9*(3*E+14)+35
    omega
  have tail := fiveTail vp vo qp qo (by omega : 0<b+2) book
  rw [show 5+(b+2)=7+b by omega] at tail
  have original := compose (compose origin pairs) rupture
  have source := compose first tail
  exact ⟨wp,wo,below,original,source,⟨w,Q,_,_,_,_,_,_,wp,wo,below,qp,qo,original,source⟩⟩

/-- With remaining reserve three, the source follows the same A pairs from
    one quarter of the shifted entry, then the physical word (5,b-6). -/
theorem reserveThreeMeeting {N Z Q j S B s v b : Nat} (count : 1≤s) (positive : 0<v)
    (reserve : Z+5=2^(3*s+3)*v) (height : 2*Z<5*N) (high : 7≤b)
    (origin : Segment N Z j S B) (rupture : Segment (pairEnd s (4*v)) Q 2 (1+b) 5) :
    let w := pairStart s v
    0<w ∧ w%2=1 ∧ w<N ∧ Z+5=4*(w+5) ∧
      Segment N Q ((j+2*s)+2) ((S+3*s)+(1+b))
        (9*(3^(2*s)*B+2^S*pairCost s)+2^(S+3*s)*5) ∧
      Segment w Q (2*s+2) (3*s+(b-1)) (9*pairCost s+2^(3*s)*35) ∧ PaidMeeting N := by
  dsimp only
  let E := pairEnd s (4*v)
  let U := pairEnd s v
  let w := pairStart s v
  have outset : 5<2^(3*s+1)*v := startLarge count positive
  have entry : Z+5=2^(3*s+1)*(4*v) := by
    rw [reserve, show 3*s+3=(3*s+1)+2 by omega,Nat.pow_add]
    change (2^(3*s+1)*4)*v=2^(3*s+1)*(4*v)
    ac_rfl
  obtain ⟨pairs,eshift⟩ := pairsFromReserve count (by omega : 0<4*v) entry
  have sourcePairs := pair_segment s v positive outset
  have wShift : w+5=2^(3*s+1)*v := Nat.sub_add_cancel (by omega)
  have even : 2^(3*s+1)*v=2*(2^(3*s)*v) := by rw [Nat.pow_succ]; ac_rfl
  have link : Z+5=4*(w+5) := by rw [entry,wShift]; ac_rfl
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have small : w<N := by omega
  have ushift : U+5=2*3^(2*s)*v := endShift count positive
  have sync : E+5=4*(U+5) := by rw [eshift,ushift]; ac_rfl
  obtain ⟨up,uo⟩ := endpointBits sourcePairs (by omega)
  obtain ⟨qp,qo⟩ := endpointBits rupture (by decide)
  have power : 4*2^(b-1)=2^(1+b) := by
    change 2^2*2^(b-1)=2^(1+b)
    rw [←Nat.pow_add,show 2+(b-1)=1+b by omega]
  have book : 2^(b-1)*Q=9*U+35 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(4:Nat))
    rw [←Nat.mul_assoc,power,rupture.book]
    change 9*E+5=4*(9*U+35)
    omega
  have clocks : 5+(b-6)=b-1 := by omega
  have tail := fiveTail up uo qp qo (by omega : 0<b-6) (by rw [clocks]; exact book)
  rw [clocks] at tail
  have original := compose (compose origin pairs) rupture
  have source := compose sourcePairs tail
  exact ⟨wp,wo,small,link,original,source,⟨w,Q,_,_,_,_,_,_,wp,wo,small,qp,qo,original,source⟩⟩

/-- The physical word A,(1,1,3) contracts the exit band and keeps the
    exact book attached to the same original seed. -/
theorem shortReentry {N Z W j S B : Nat} (large : 4831≤N) (above : N≤Z)
    (height : 2*Z<5*N) (origin : Segment N Z j S B) (tail : Segment Z W 5 8 287) :
    Segment N W (j+5) (S+8) (243*B+2^S*287) ∧ W<Z ∧
      (Descended N ∨ (N≤W ∧ 2*W<5*N ∧ W-N<Z-N)) := by
  have margin (x : Nat) (floor : 23≤x) : 243*x+287<256*x := by omega
  have size : 23≤Z := Nat.le_trans (by omega : 23≤N) above
  have book : 256*W=243*Z+287 := tail.book
  have drop := Nat.lt_of_mul_lt_mul_left (show 256*W<256*Z by rw [book]; exact margin Z size)
  have history := compose origin tail
  refine ⟨history,drop,?_⟩
  by_cases below : W<N
  · obtain ⟨wp,wo⟩ := endpointBits tail (by decide)
    exact Or.inl ⟨W,_,_,_,wp,wo,below,history⟩
  · have stillAbove : N≤W := by omega
    exact Or.inr ⟨stillAbove,by omega,Nat.sub_lt_sub_right stillAbove drop⟩

end CollatzCharacterBridge.Front4bAM2ARun

#print axioms CollatzCharacterBridge.Front4bAM2ARun.pairsFromReserve
#print axioms CollatzCharacterBridge.Front4bAM2ARun.adaptivePrice
#print axioms CollatzCharacterBridge.Front4bAM2ARun.adaptiveMeeting
#print axioms CollatzCharacterBridge.Front4bAM2ARun.reserveThreeMeeting
#print axioms CollatzCharacterBridge.Front4bAM2ARun.shortReentry
