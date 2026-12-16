import Front4bAM2ARun

namespace CollatzCharacterBridge.Front4bNR65Calendar

open A2PairFiveHigh (pairEnd pairCost)
open A2SecondSwitchWordCompiler (compile_word)
open Front4bAM2ARun (pairsFromReserve)
open StagedCylinder (Segment compose)

set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def reserve (x : Nat) : Nat := 139*x+3767
def nextM (x : Nat) : Nat := 3277+4374*(x/4096)
def mCost : Nat → Nat
  | 0 => 0
  | r+1 => 3^(7*r)*3767+2048*mCost r

private theorem mResidue {x : Nat} (multiple : 4096∣reserve x) : x%4096=3067 := by
  have product : (1827*reserve x)%4096=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd multiple 1827)
  have expansion : 1827*reserve x=4096*(62*x+1680)+(x+1029) := by
    unfold reserve
    rw [Nat.mul_add 1827,←Nat.mul_assoc, Nat.mul_add 4096]
    omega
  rw [expansion,Nat.add_mod,Nat.mul_mod 4096] at product
  simp only [Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod] at product
  omega

private theorem mTransport {x y : Nat} (word : Segment x y 7 11 3767) :
    2048*reserve y=2187*reserve x := by
  have book : 2048*y=2187*x+3767 := word.book
  unfold reserve
  calc
    _ = 139*(2048*y)+2048*3767 := by rw [Nat.mul_add]; ac_rfl
    _ = 2187*(139*x)+(139+2048)*3767 := by rw [book,Nat.mul_add,Nat.add_mul]; ac_rfl
    _ = _ := by rw [Nat.mul_add]

/-- The arithmetic gate creates the seven exact physical returns of M. -/
theorem physicalM {x : Nat} (multiple : 4096∣reserve x) :
    Segment x (nextM x) 7 11 3767 ∧ 2048*reserve (nextM x)=2187*reserve x := by
  have residue := mResidue multiple
  have q := Nat.mod_add_div x 4096
  rw [residue] at q
  have book : 2048*nextM x=2187*x+3767 := by unfold nextM; omega
  have path := compile_word [1,2,1,2,1,2,2] (by omega : 0<x) (by omega : x%2=1)
    (by unfold nextM; omega) (by unfold nextM; omega) (by intro a ha; simp at ha; omega) book
  exact ⟨path,mTransport path⟩

theorem mRequiresReserve {x y : Nat} (word : Segment x y 7 11 3767) : 4096∣reserve x := by
  have odd : y%2=1 := by rw [←A2Header.physical_endpoint word.physical]; exact step_odd _
  have even : 2∣reserve y := Nat.dvd_of_mod_eq_zero (by unfold reserve; omega)
  obtain ⟨c,twice⟩ := even
  have transport := mTransport word
  have multiple : 4096∣2187*reserve x := ⟨c,by rw [←transport,twice,←Nat.mul_assoc]⟩
  have cancel := Nat.dvd_gcd_mul_iff_dvd_mul.mpr multiple
  rwa [show Nat.gcd 4096 2187=1 by decide,Nat.one_mul] at cancel

private theorem mRun {R x u : Nat} (even : 2∣u) (entry : reserve x=2048^R*u) :
    ∃ e, Segment x e (7*R) (11*R) (mCost R) ∧ reserve e=2187^R*u := by
  induction R generalizing x u with
  | zero =>
    have same : Segment x x 0 0 0 := ⟨A2Header.Physical.refl _,by simp⟩
    simp only [Nat.pow_zero,Nat.one_mul] at entry
    exact ⟨x,same,by simpa only [Nat.pow_zero,Nat.one_mul] using entry⟩
  | succ r ih =>
    obtain ⟨v,twice⟩ := even
    have multiple : 4096∣reserve x := ⟨2048^r*v,by
      rw [entry,Nat.pow_succ,twice]
      change (2048^r*2048)*(2*v)=(2048*2)*(2048^r*v)
      ac_rfl⟩
    obtain ⟨first,transport⟩ := physicalM multiple
    have next : reserve (nextM x)=2048^r*(2187*u) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2048:Nat))
      rw [transport,entry,Nat.pow_succ]
      ac_rfl
    have stillEven : 2∣2187*u := Nat.dvd_mul_left_of_dvd ⟨v,twice⟩ 2187
    obtain ⟨e,later,last⟩ := ih stillEven next
    have path := compose first later
    rw [Nat.mul_succ,Nat.mul_succ,Nat.add_comm (7*r) 7,Nat.add_comm (11*r) 11]
    refine ⟨e,path,?_⟩
    rw [last,Nat.pow_succ,Nat.mul_assoc]

private theorem oddMacroPower (r : Nat) : (2187:Nat)^r%2=1 := by
  rw [Nat.pow_mod 2187 r 2]
  change (1:Nat)^r%2=1
  simp

private theorem exhaustedBits {L v e : Nat} (long : 4≤L)
    (gate : reserve e=3072+834*8^L*v) : (reserve e)%4096=3072 := by
  have divisor : (4096:Nat)∣8^L := Nat.pow_dvd_pow 8 long
  have product : (4096:Nat)∣834*8^L*v :=
    Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd divisor 834) v
  rw [gate,Nat.add_mod,Nat.mod_eq_zero_of_dvd product]

private theorem shiftedExhaustion {e d : Nat} (book : reserve e=3072+834*d) : e+5=6*d := by
  unfold reserve at book
  omega

private theorem gateEven {R L u v : Nat} (gate : 2187^R*u=3072+834*8^L*v) : 2∣u := by
  have modEq := congrArg (fun n : Nat => n%2) gate
  change (2187^R*u)%2=(3072+834*8^L*v)%2 at modEq
  rw [Nat.mul_mod (2187^R) u 2,oddMacroPower] at modEq
  simp only [Nat.one_mul,Nat.mod_mod] at modEq
  have h : (3072+834*8^L*v)%2=0 := by
    rw [Nat.add_mod,Nat.mul_mod (834*8^L) v 2,Nat.mul_mod 834 (8^L) 2]
    simp
  exact Nat.dvd_of_mod_eq_zero (modEq.trans h)

/-- Transport the two entry equalities to the physical renewal, and to
    the real P-pair tail. The reserve also excludes one more M there. -/
theorem calendar {N x j S B R L u v : Nat} (long : 4≤L) (live : 0<v)
    (origin : Segment N x j S B) (entry : reserve x=2048^R*u)
    (gate : 2187^R*u=3072+834*8^L*v) :
    let z := pairEnd L (3*v)
    ∃ e, (∀ y, ¬Segment e y 7 11 3767) ∧ (reserve e)%4096=3072 ∧
      Segment x e (7*R) (11*R) (mCost R) ∧ Segment e z (2*L) (3*L) (pairCost L) ∧
      Segment N z (j+(7*R+2*L)) (S+(11*R+3*L))
        (3^(7*R+2*L)*B+2^S*(3^(2*L)*mCost R+2^(11*R)*pairCost L)) ∧
      z+5=6*9^L*v := by
  dsimp only
  obtain ⟨e,first,reached⟩ := mRun (gateEven gate) entry
  have finalReserve := reached.trans gate
  have cut := exhaustedBits long finalReserve
  have pairGate : e+5=2^(3*L+1)*(3*v) := by
    have shifted := shiftedExhaustion (d:=8^L*v) (by rwa [←Nat.mul_assoc])
    rw [shifted,Nat.pow_succ,Nat.pow_mul 2 3 L]
    change (2*3)*(8^L*v)=(8^L*2)*(3*v)
    ac_rfl
  obtain ⟨pairs,last⟩ := pairsFromReserve (by omega : 1≤L) (by omega : 0<3*v) pairGate
  have full := compose origin (compose first pairs)
  refine ⟨e,?_,cut,first,pairs,full,?_⟩
  · intro y extra
    have contradiction := Nat.mod_eq_zero_of_dvd (mRequiresReserve extra)
    rw [cut] at contradiction
    contradiction
  · rw [last,Nat.pow_mul 3 2 L]
    change 2*9^L*(3*v)=(2*3)*9^L*v
    ac_rfl

/-- In the ternary phase left by U_h the empty M-prefix is impossible.
    At least one physical M must start at the transfer cut. -/
theorem entryAfterChange {x R L u v : Nat} (phase : x%3=2)
    (entry : reserve x=2048^R*u) (gate : 2187^R*u=3072+834*8^L*v) :
    0<R ∧ x%4096=3067 := by
  cases R with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at entry gate
    have shape := shiftedExhaustion (d:=8^L*v) (by
      have b := entry.trans gate
      rwa [←Nat.mul_assoc])
    omega
  | succ r =>
    obtain ⟨d,twice⟩ := gateEven gate
    have multiple : 4096∣reserve x := ⟨2048^r*d,by
      rw [entry,Nat.pow_succ,twice]
      change (2048^r*2048)*(2*d)=(2048*2)*(2048^r*d)
      ac_rfl⟩
    exact ⟨Nat.succ_pos _,mResidue multiple⟩

/-- The active run-of-ones phase has only two factors of two in the
    NR65 reserve, while the first two entry equalities need at least three. -/
theorem activeOnesExcluded {x h m R L u v : Nat} (length : 2≤h) (long : 4≤L)
    (phase : x+1=18*2^h*m) (entry : reserve x=2048^R*u)
    (gate : 2187^R*u=3072+834*8^L*v) : False := by
  have multiple : (4:Nat)∣2^h := Nat.pow_dvd_pow 2 length
  obtain ⟨d,form⟩ := multiple
  rw [form] at phase
  have shape : x+1=72*(d*m) := by
    rw [phase]
    change (18*(4*d))*m=(18*4)*(d*m)
    ac_rfl
  have eq : reserve x%8=4 := by unfold reserve; omega
  cases R with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at entry gate
    have other : reserve x%4096=3072 := exhaustedBits long (entry.trans gate)
    have reduced := Nat.mod_mul_right_mod (reserve x) 8 512
    change (reserve x%4096)%8=reserve x%8 at reduced
    rw [other,eq] at reduced
    contradiction
  | succ r =>
    rw [Nat.pow_succ,show (2048:Nat)=8*256 by decide] at entry
    have divides : 8∣reserve x := ⟨2048^r*256*u,by rw [entry]; ac_rfl⟩
    have other := Nat.mod_eq_zero_of_dvd divides
    rw [eq] at other
    contradiction

end CollatzCharacterBridge.Front4bNR65Calendar

#print axioms CollatzCharacterBridge.Front4bNR65Calendar.physicalM
#print axioms CollatzCharacterBridge.Front4bNR65Calendar.mRequiresReserve
#print axioms CollatzCharacterBridge.Front4bNR65Calendar.calendar
#print axioms CollatzCharacterBridge.Front4bNR65Calendar.activeOnesExcluded
#print axioms CollatzCharacterBridge.Front4bNR65Calendar.entryAfterChange
