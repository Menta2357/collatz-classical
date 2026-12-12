import Q81ProtectedActivation

namespace CollatzCharacterBridge.Q81HighOneWitness

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory)
open Q81ProtectedActivation (Inside WeakEscape)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 850000
set_option maxRecDepth 14000

/-- This infinite class first crosses 4N at return four with a one.
Another one, a two, and a one are physical and cannot pay the exact
balance at these three cuts by height alone. -/
theorem weakOneWitness {t : Nat} (residue : t%128=114) :
    WeakEscape t 4 ∧
    Segment (orbit (X t) 4) (orbit (X t) 5) 1 1 1 ∧
    Segment (orbit (X t) 5) (orbit (X t) 6) 1 2 1 ∧
    Segment (orbit (X t) 6) (orbit (X t) 7) 1 1 1 ∧
    Segment (X t) (orbit (X t) 6) 6 7 665 ∧
    Segment (X t) (orbit (X t) 7) 7 8 2123 ∧
    Segment (seed t) (orbit (X t) 7) 74 114 (3^7*B67+2^106*2123) ∧
    8*seed t<orbit (X t) 5 ∧
    6*seed t<orbit (X t) 6 ∧
    9*seed t<orbit (X t) 7 := by
  obtain ⟨floor,nx,cap,phase,origin⟩ := pivotHistory t
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  have lowerX : 9*seed t<8*X t := by
    have hist := origin.book
    simp only [Nat.reducePow] at hist
    omega
  have dyadic : X t%512=447 := by
    rw [Front4bQ81C7Next.xAffine t]
    omega
  let q := (X t+1)/64
  have start : 2^(5+1)*q-1=X t := by dsimp only [q]; omega
  have qPos : 0<q := by dsimp only [q]; omega
  have ternary : q%8=7 := by dsimp only [q]; omega
  obtain ⟨endFive,run⟩ := FixedSourceRun.ones_prefix 5 q qPos
  rw [start] at endFive run
  have bookOnes (i : Nat) (live : i≤5) :
      Segment (X t) (orbit (X t) i) i i (3^i-2^i) :=
    A2HalfAdaptive.ones_segment (X t) i xPos xOdd (fun j hj => run j (by omega))
  have before : ∀ i≤3, Inside t (orbit (X t) i) := by
    intro i hi
    have book := (bookOnes i (by omega)).book
    change X t≤orbit (X t) i ∧ orbit (X t) i<4*seed t
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with h|h|h|h <;> subst i <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at book <;> omega
  have firstFour : Segment (X t) (orbit (X t) 4) 4 4 65 := bookOnes 4 (by decide)
  have firstFive : Segment (X t) (orbit (X t) 5) 5 5 211 := bookOnes 5 (by decide)
  have fourthBook : 16*orbit (X t) 4=81*X t+65 := firstFour.book
  have fifthBook : 32*orbit (X t) 5=243*X t+211 := firstFive.book
  have high : 4*seed t≤orbit (X t) 4 := by omega
  have width : orbit (X t) 4<6*seed t := by omega
  have nextOne : Segment (orbit (X t) 4) (orbit (X t) 5) 1 1 1 :=
    P5R3S5.step_segment _ 1 (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (by decide)
      (run 4 (by decide))
  have origFive : Segment (seed t) (orbit (X t) 5) (67+3+2) (106+4+1)
      (3*(3^(3+1)*B67+2^106*65)+2^(106+4)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose (compose origin firstFour) nextOne
  have first : WeakEscape t 4 :=
    ⟨3,4,65,1,by decide,before,high,width,by decide,by decide,firstFour,nextOne,origFive⟩
  let P := (729*q-1)/2
  have pPos : 0<P := by dsimp only [P]; omega
  have pPhase : P%4=3 := by dsimp only [P]; omega
  have pBook : 4*P=3*orbit (X t) 5+1 := by
    rw [endFive]
    dsimp only [P]
    simp only [Nat.reducePow]
    omega
  have weakBreak : Segment (orbit (X t) 5) P 1 2 1 :=
    compile_word [2] (orbit_pos _ xPos _) (orbit_odd _ xOdd _) pPos (by omega)
      (by simp [ValWord]) pBook
  have pEnd : orbit (X t) 6=P := by
    rw [show (6:Nat)=5+1 by decide,orbit_add]
    exact A2Header.physical_endpoint weakBreak.physical
  rw [←pEnd] at weakBreak pPhase
  obtain ⟨a,alive,af⟩ := P5R3S5.actual_step_factor (orbit (X t) 6) (orbit_odd _ xOdd 6)
  have isOne : a=1 := by
    by_cases small : a=1
    · exact small
    have pow : 4∣(2:Nat)^a := Nat.pow_dvd_pow 2 (show 2≤a by omega)
    have dvd : 4∣3*orbit (X t) 6+1 := by
      rw [af]
      exact Nat.dvd_trans pow (Nat.dvd_mul_right _ _)
    have modZero := Nat.mod_eq_zero_of_dvd dvd
    omega
  rw [isOne] at af
  have last : Segment (orbit (X t) 6) (orbit (X t) 7) 1 1 1 :=
    P5R3S5.step_segment _ 1 (orbit_pos _ xPos 6) (orbit_odd _ xOdd 6) (by decide) af
  have firstSix : Segment (X t) (orbit (X t) 6) 6 7 665 := compose firstFive weakBreak
  have firstSeven : Segment (X t) (orbit (X t) 7) 7 8 2123 := compose firstSix last
  have sixthBook : 128*orbit (X t) 6=729*X t+665 := firstSix.book
  have seventhBook : 256*orbit (X t) 7=2187*X t+2123 := firstSeven.book
  exact ⟨first,nextOne,weakBreak,last,firstSix,firstSeven,compose origin firstSeven,
    by omega,by omega,by omega⟩

end CollatzCharacterBridge.Q81HighOneWitness
