import A2CertifiedLanding
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Front4bNR65Terminal

open A2CertifiedLanding (Descended PaidMeeting)
open A2SecondSwitchWordCompiler (compile_word)
open StagedCylinder (Segment compose)

set_option maxHeartbeats 400000

/-- The NR64 modular guard, applied to the quotient before removing
    any possible extra twos, forces the required ternary phase. -/
theorem ternaryQuotient {Z k m : Nat} (zPhase : (Z+5)%3=0) (kPhase : 4^k%9=7)
    (factor : 3*Z+1=2^(2*k+1)*m) : m%9=8 := by
  have power : (2:Nat)^(2*k+1)=2*4^k := by
    rw [Nat.pow_succ 2 (2*k),Nat.pow_mul 2 2 k]
    change 4^k*2=2*4^k
    exact Nat.mul_comm _ _
  have residue : (2:Nat)^(2*k+1)%9=5 := by
    rw [power,Nat.mul_mod 2 (4^k) 9,kPhase]
  have modEquation := congrArg (fun x : Nat => x%9) factor
  change (3*Z+1)%9=((2:Nat)^(2*k+1)*m)%9 at modEquation
  rw [Nat.mul_mod (2^(2*k+1)) m 9,residue] at modEquation
  omega

def paidSource (m : Nat) : Nat := 4*((m+1)/9)-1

/-- For an odd quotient the threshold exponent is exact, and two ones
    from the smaller source land at that same physical endpoint. -/
theorem oddTerminal {N Z j S B k m : Nat} (zp : 0<Z) (zo : Z%2=1)
    (origin : Segment N Z j S B) (factor : 3*Z+1=2^(2*k+1)*m)
    (mo : m%2=1) (phase : m%9=8) (price : 4*(m+1)<9*(N+1)) :
    let w := paidSource m
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N m (j+1) (S+(2*k+1)) (3*B+2^S) ∧
      Segment w m 2 2 5 ∧ PaidMeeting N := by
  dsimp only
  have mp : 0<m := by omega
  have size : 0<paidSource m ∧ paidSource m%2=1 ∧ paidSource m<N := by
    unfold paidSource
    omega
  have sb : 4*m=9*paidSource m+5 := by unfold paidSource; omega
  have source : Segment (paidSource m) m 2 2 5 :=
    compile_word [1,1] size.1 size.2.1 mp mo (by intro a ha; simp at ha; omega) sb
  have last : Segment Z m 1 (2*k+1) 1 :=
    ⟨A2Header.Physical.edge zp zo mp mo (by omega) factor,factor.symm⟩
  have history : Segment N m (j+1) (S+(2*k+1)) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin last
  exact ⟨size.1,size.2.1,size.2.2,history,source,
    ⟨paidSource m,m,_,_,_,_,_,_,size.1,size.2.1,size.2.2,mp,mo,history,source⟩⟩

/-- An even quotient leaves at least one extra actual division, which
    suffices for descent from the strict band m<2N. -/
theorem evenTerminal {N Z j S B k m : Nat} (zp : 0<Z) (zo : Z%2=1)
    (origin : Segment N Z j S B) (factor : 3*Z+1=2^(2*k+1)*m)
    (even : m%2=0) (height : m<2*N) :
    ∃ a, 2*k+2≤a ∧ 2*step Z≤m ∧
      Segment N (step Z) (j+1) (S+a) (3*B+2^S) ∧ Descended N := by
  let e := 2*k+1
  have extra : 2^(e+1) ∣ 3*Z+1 := by
    obtain ⟨q,hm⟩ := Nat.dvd_of_mod_eq_zero even
    refine ⟨q,?_⟩
    change 3*Z+1=2^(e+1)*q
    change 3*Z+1=2^e*m at factor
    rw [factor,hm,Nat.pow_succ 2 e]
    ac_rfl
  obtain ⟨a,ap,actual⟩ := P5R3S5.actual_step_factor Z zo
  have exactOdd := (P5R3S5.exact_reserve (step_odd Z) actual).2
  have strong : e+1≤a := by
    by_cases good : e+1≤a
    · exact good
    · exact (exactOdd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : a+1≤e+1)) extra)).elim
  have bound := Nat.mul_le_mul_right (step Z)
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong)
  change 3*Z+1=2^e*m at factor
  rw [←actual,factor,Nat.pow_succ 2 e,Nat.mul_assoc] at bound
  have half : 2*step Z≤m := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))
  have history : Segment N (step Z) (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using
      compose origin (P5R3S5.step_segment Z a zp zo ap actual)
  have below : step Z<N := by omega
  exact ⟨a,by change (2*k+1)+1≤a at strong; omega,half,history,
    ⟨step Z,_,_,_,step_pos Z,step_odd Z,below,history⟩⟩

/-- The terminal parity split transported to the Front4b model.
    The ternary guard is required only if the quotient is odd. -/
theorem terminalSplit {N Z j S B k m : Nat} (zp : 0<Z) (zo : Z%2=1)
    (origin : Segment N Z j S B) (factor : 3*Z+1=2^(2*k+1)*m) (height : m<2*N)
    (guard : m%2=1 → (Z+5)%3=0 ∧ 4^k%9=7) :
    (m%2=0 ∧ Descended N) ∨ (m%2=1 ∧ PaidMeeting N) := by
  by_cases odd : m%2=1
  · obtain ⟨zPhase,kPhase⟩ := guard odd
    have phase := ternaryQuotient zPhase kPhase factor
    obtain ⟨_,_,_,_,_,paid⟩ := oddTerminal zp zo origin factor odd phase (by omega)
    exact Or.inr ⟨odd,paid⟩
  · have even : m%2=0 := by omega
    obtain ⟨_,_,_,_,descent⟩ := evenTerminal zp zo origin factor even height
    exact Or.inl ⟨even,descent⟩

/-- At the end of a real A pair the checkpoint already has the ternary
    phase needed by the guarded terminal. The earlier history composes. -/
theorem terminalAfterA {N X Z j S B k m : Nat} (origin : Segment N X j S B)
    (lastA : Segment X Z 2 3 5) (factor : 3*Z+1=2^(2*k+1)*m) (height : m<2*N)
    (exponent : m%2=1 → 4^k%9=7) :
    (m%2=0 ∧ Descended N) ∨ (m%2=1 ∧ PaidMeeting N) := by
  have zp : 0<Z := by
    rw [←A2Header.physical_endpoint lastA.physical]
    exact step_pos (step X)
  have zo : Z%2=1 := by
    rw [←A2Header.physical_endpoint lastA.physical]
    exact step_odd (step X)
  have book : 8*Z=9*X+5 := lastA.book
  have zPhase : (Z+5)%3=0 := by omega
  exact terminalSplit zp zo (compose origin lastA) factor height (fun odd => ⟨zPhase,exponent odd⟩)

/-- Produce the unique next physical return and its exact book, then
    discharge it by terminal parity. No actual exit valuation is assumed. -/
theorem terminalReturn {N Z j S B k m : Nat} (zp : 0<Z) (zo : Z%2=1)
    (origin : Segment N Z j S B) (factor : 3*Z+1=2^(2*k+1)*m) (height : m<2*N)
    (guard : m%2=1 → (Z+5)%3=0 ∧ 4^k%9=7) :
    ∃ Y a, Segment Z Y 1 a 1 ∧ Segment N Y (j+1) (S+a) (3*B+2^S) ∧
      (Descended N ∨ PaidMeeting N) := by
  obtain ⟨a,live,real⟩ := P5R3S5.actual_step_factor Z zo
  have tail := P5R3S5.step_segment Z a zp zo live real
  have history : Segment N (step Z) (j+1) (S+a) (3*B+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose origin tail
  rcases terminalSplit zp zo origin factor height guard with ⟨_,descent⟩ | ⟨_,paid⟩
  · exact ⟨step Z,a,tail,history,Or.inl descent⟩
  · exact ⟨step Z,a,tail,history,Or.inr paid⟩

end CollatzCharacterBridge.Front4bNR65Terminal

#print axioms CollatzCharacterBridge.Front4bNR65Terminal.ternaryQuotient
#print axioms CollatzCharacterBridge.Front4bNR65Terminal.oddTerminal
#print axioms CollatzCharacterBridge.Front4bNR65Terminal.evenTerminal
#print axioms CollatzCharacterBridge.Front4bNR65Terminal.terminalSplit
#print axioms CollatzCharacterBridge.Front4bNR65Terminal.terminalAfterA
#print axioms CollatzCharacterBridge.Front4bNR65Terminal.terminalReturn
