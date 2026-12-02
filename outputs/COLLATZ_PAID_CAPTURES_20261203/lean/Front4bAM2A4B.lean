import Front4bAM2ARun
import P5D1Structure

namespace CollatzCharacterBridge.Front4bAM2A4B

open A2CertifiedLanding (Descended PaidMeeting)
open A2Header (physical_endpoint)
open A2SecondSwitchWordCompiler (compile_word)
open Front4bAM2RowZero (entryCut lowCut entryCost cutCost)
open StagedCylinder (Segment compose)

def sourceOfOnes (p v : Nat) : Nat := 2^(p+1)*v-1
def endOfOnes (p v : Nat) : Nat := 2*3^p*v-1

private theorem endpointBits {x y j S B : Nat} (history : Segment x y j S B) (live : 0<j) :
    0<y ∧ y%2=1 := by
  rw [←physical_endpoint history.physical,show j=(j-1)+1 by omega]
  exact ⟨step_pos _,step_odd _⟩

private theorem sourceShift {p v : Nat} (positive : 0<v) :
    sourceOfOnes p v+1=2^(p+1)*v :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) positive)

private theorem endShift {p v : Nat} (positive : 0<v) :
    endOfOnes p v+1=2*3^p*v :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) positive)

/-- A paid prefix of p physical ones when the shifted original cut has
    at least p+3 powers of two. -/
theorem paidOnesPrefix {N E p power v : Nat} (positive : 0<v) (budget : p+3≤power)
    (reserve : E+7=2^power*v) (height : E+7<4*(N+1)) :
    let w := sourceOfOnes p v
    0<w ∧ w%2=1 ∧ w<N ∧ Segment w (endOfOnes p v) p p (3^p-2^p) := by
  dsimp only
  have live : 0<2^p*v := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have even : 2^(p+1)*v=2*(2^p*v) := by rw [Nat.pow_succ]; ac_rfl
  have shift := sourceShift (p:=p) positive
  have wp : 0<sourceOfOnes p v := by omega
  have wo : (sourceOfOnes p v)%2=1 := by omega
  have balance : 4*(sourceOfOnes p v+1)=2^(p+3)*v := by
    rw [shift,show p+3=(p+1)+2 by omega,Nat.pow_add 2 (p+1) 2]
    change 4*(2^(p+1)*v)=(2^(p+1)*4)*v
    ac_rfl
  have mono := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) budget)
  rw [←balance,←reserve] at mono
  have small : sourceOfOnes p v<N := by omega
  have physical : orbit (sourceOfOnes p v) p=endOfOnes p v ∧
      FixedSourceRun.Ones (sourceOfOnes p v) p := FixedSourceRun.ones_prefix p v positive
  have path := A2HalfAdaptive.ones_segment (sourceOfOnes p v) p wp wo physical.2
  rw [physical.1] at path
  exact ⟨wp,wo,small,path⟩

/-- After the supplied physical (6,b), the same terminal is reached from
    the paid source via 2*r ones followed by (3,b+2). -/
theorem captureAfterSix {N E F Q j S B r v b : Nat} (count : 1≤r) (positive : 0<v)
    (reserve : E+7=2^(3*r+2)*v) (finalReserve : F+7=4*3^(2*r)*v)
    (height : E+7<4*(N+1)) (origin : Segment N F j S B)
    (rupture : Segment F Q 2 (6+b) 67) :
    let w := sourceOfOnes (2*r) v
    0<w ∧ w%2=1 ∧ w<N ∧ 2^(r+1)*(w+1)=E+7 ∧
      Segment N Q (j+2) (S+(6+b)) (9*B+2^S*67) ∧
      Segment w Q (2*r+2) (2*r+(5+b)) (9*(3^(2*r)-2^(2*r))+2^(2*r)*11) ∧
      PaidMeeting N := by
  dsimp only
  let w := sourceOfOnes (2*r) v
  let V := endOfOnes (2*r) v
  obtain ⟨wp,wo,small,initial⟩ := paidOnesPrefix positive (by omega : 2*r+3≤3*r+2) reserve height
  have price : 2^(r+1)*(w+1)=E+7 := by
    change 2^(r+1)*(sourceOfOnes (2*r) v+1)=E+7
    rw [sourceShift positive,reserve,←Nat.mul_assoc,←Nat.pow_add,
        show r+1+(2*r+1)=3*r+2 by omega]
  have vshift : V+1=2*(3^(2*r)*v) := by
    rw [←Nat.mul_assoc]
    exact endShift positive
  have fshift : F+7=4*(3^(2*r)*v) := by rwa [←Nat.mul_assoc]
  have cut : 2*V=F+5 := by omega
  obtain ⟨vp,vo⟩ := endpointBits initial (by omega : 0<2*r)
  obtain ⟨qp,qo⟩ := endpointBits rupture (by decide)
  have powers : 2*2^(3+(b+2))=2^(6+b) := by
    change 2^1*2^(3+(b+2))=2^(6+b)
    rw [←Nat.pow_add,show 1+(3+(b+2))=6+b by omega]
  have book : 2^(3+(b+2))*Q=9*V+11 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat))
    rw [←Nat.mul_assoc,powers,rupture.book]
    change 9*F+67=2*(9*V+11)
    omega
  have tail : Segment V Q 2 (3+(b+2)) 11 :=
    compile_word [3,b+2] vp vo qp qo (by intro a ha; simp at ha; omega) book
  rw [show 3+(b+2)=5+b by omega] at tail
  have original := compose origin rupture
  have source := compose initial tail
  exact ⟨wp,wo,small,price,original,source,⟨w,Q,_,_,_,_,_,_,wp,wo,small,qp,qo,original,source⟩⟩

def bEnd (r v : Nat) : Nat := 4*9^r*v-7

/-- A B-run consists of physical (2,1) pairs and carries its exact
    shifted coordinate and additive, even for small positive cofactors. -/
theorem bRun {E r v : Nat} (count : 1≤r) (positive : 0<v)
    (reserve : E+7=2^(3*r+2)*v) :
    Segment E (bEnd r v) (2*r) (3*r) (7*(9^r-8^r)) ∧
      bEnd r v+7=4*3^(2*r)*v := by
  have bound : (9:Nat)≤9^r :=
    Nat.pow_le_pow_right (by decide : 0<(9:Nat)) count
  have scaled := Nat.mul_le_mul_right v bound
  have enough : 7≤4*9^r*v := by
    rw [Nat.mul_assoc]
    omega
  have shifted : bEnd r v+7=4*9^r*v := Nat.sub_add_cancel enough
  have initial : 2^(3*r+1+1)*v-7=E := by rw [show 3*r+1+1=3*r+2 by omega,←reserve]; omega
  have physical := P5D1Structure.negative_pair_prefix r 1 v positive
  rw [initial] at physical
  have factor : 2^(3*r+2)=8^r*4 := by rw [Nat.pow_add,Nat.pow_mul]
  have book := P5D1Structure.shifted_book E (bEnd r v) (8^r) (9^r)
    (by rw [shifted,reserve,factor]; ac_rfl)
    (Nat.pow_le_pow_left (by decide : (8:Nat)≤9) r)
  refine ⟨⟨physical,?_⟩,?_⟩
  · simpa only [Nat.pow_mul] using book
  · simpa only [Nat.pow_mul] using shifted

private theorem entryBits (q : Nat) : 0<entryCut q ∧ (entryCut q)%2=1 := by
  change 0<24571+131072*q ∧ (24571+131072*q)%2=1
  omega

def reentryParameter (t : Nat) : Nat := 29494458663+2^35*t
def nextParameter (t : Nat) : Nat := 26937555680+3^22*t

/-- The real word AM,(2),A^4,B,(1,3) returns to the AM,(2) class. -/
theorem reentryWord (t : Nat) :
    Segment (entryCut (reentryParameter t)) (entryCut (nextParameter t)) 22 35 167262648445 := by
  have book : 2^35*entryCut (nextParameter t)=3^22*entryCut (reentryParameter t)+167262648445 := by
    change 34359738368*(24571+131072*(26937555680+31381059609*t))=
      31381059609*(24571+131072*(29494458663+34359738368*t))+167262648445
    omega
  exact compile_word [1,2,1,2,1,2,1,2,2,2,1,2,1,2,1,2,1,2,2,1,1,3]
    (entryBits _).1 (entryBits _).2 (entryBits _).1 (entryBits _).2
    (by intro a ha; simp at ha; omega) book

def secondReentryParameter (t : Nat) : Nat := 31875479847+2^35*t
def secondNextParameter (t : Nat) : Nat := 29112163848+3^22*t

/-- The real word AM,(2),A^4,B,(2,2) also returns to the AM,(2) class. -/
theorem secondReentryWord (t : Nat) :
    Segment (entryCut (secondReentryParameter t)) (entryCut (secondNextParameter t))
      22 35 171557615741 := by
  have book : 2^35*entryCut (secondNextParameter t)=3^22*entryCut (secondReentryParameter t)+171557615741 := by
    change 34359738368*(24571+131072*(29112163848+31381059609*t))=
      31381059609*(24571+131072*(31875479847+34359738368*t))+171557615741
    omega
  exact compile_word [1,2,1,2,1,2,1,2,2,2,1,2,1,2,1,2,1,2,2,1,2,2]
    (entryBits _).1 (entryBits _).2 (entryBits _).1 (entryBits _).2
    (by intro a ha; simp at ha; omega) book

/-- Both physical reentry books contract by at least the same factor.
    On each surviving step the original seed and absolute history persist. -/
theorem reentryFromBook {N X W j S B D : Nat} (floor : 4831≤X) (cost : D≤171557615741)
    (height : 4*X<11*N) (origin : Segment N X j S B) (tail : Segment X W 22 35 D) :
    Segment N W (j+22) (S+35) (3^22*B+2^S*D) ∧ 256*W≤235*X ∧ W<X ∧
      (Descended N ∨ (N≤W ∧ 4*W<11*N ∧ W-N<X-N)) := by
  have book : 34359738368*W=31381059609*X+D := tail.book
  have contraction : 256*W≤235*X := by omega
  have drop : W<X := by omega
  have history := compose origin tail
  refine ⟨history,contraction,drop,?_⟩
  by_cases below : W<N
  · obtain ⟨wp,wo⟩ := endpointBits tail (by decide)
    exact Or.inl ⟨W,_,_,_,wp,wo,below,history⟩
  · have stillAbove : N≤W := Nat.le_of_not_gt below
    exact Or.inr ⟨stillAbove,by omega,Nat.sub_lt_sub_right stillAbove drop⟩

private theorem entryFloor (q : Nat) : 4831≤entryCut q :=
  Nat.le_trans (by decide : 4831≤24571) (Nat.le_add_right 24571 _)

theorem repeatableReentry {N t j S B : Nat}
    (height : 4*entryCut (reentryParameter t)<11*N)
    (origin : Segment N (entryCut (reentryParameter t)) j S B) :
    let X := entryCut (reentryParameter t)
    let W := entryCut (nextParameter t)
    Segment N W (j+22) (S+35) (3^22*B+2^S*167262648445) ∧ 256*W≤235*X ∧ W<X ∧
      (Descended N ∨ (N≤W ∧ 4*W<11*N ∧ W-N<X-N)) :=
  reentryFromBook (entryFloor _) (by decide) height origin (reentryWord t)

theorem repeatableSecondReentry {N t j S B : Nat}
    (height : 4*entryCut (secondReentryParameter t)<11*N)
    (origin : Segment N (entryCut (secondReentryParameter t)) j S B) :
    let X := entryCut (secondReentryParameter t)
    let W := entryCut (secondNextParameter t)
    Segment N W (j+22) (S+35) (3^22*B+2^S*171557615741) ∧ 256*W≤235*X ∧ W<X ∧
      (Descended N ∨ (N≤W ∧ 4*W<11*N ∧ W-N<X-N)) :=
  reentryFromBook (entryFloor _) (by decide) height origin (secondReentryWord t)

end CollatzCharacterBridge.Front4bAM2A4B

#print axioms CollatzCharacterBridge.Front4bAM2A4B.paidOnesPrefix
#print axioms CollatzCharacterBridge.Front4bAM2A4B.captureAfterSix
#print axioms CollatzCharacterBridge.Front4bAM2A4B.reentryWord
#print axioms CollatzCharacterBridge.Front4bAM2A4B.repeatableReentry
#print axioms CollatzCharacterBridge.Front4bAM2A4B.bRun
#print axioms CollatzCharacterBridge.Front4bAM2A4B.secondReentryWord
#print axioms CollatzCharacterBridge.Front4bAM2A4B.reentryFromBook
#print axioms CollatzCharacterBridge.Front4bAM2A4B.repeatableSecondReentry
