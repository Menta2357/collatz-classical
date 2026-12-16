import Q81RechargeBalance
import Q81HardOrbit

namespace CollatzCharacterBridge.Q81RechargeWitness

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X B67 pivotHistory xAffine)
open Front4bRowC7 (seed)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

/-- This realized Q81 class crosses 9N after a pure hop, then returns
to the high band below the checkpoint preceding the whole connector. -/
theorem first_overflow_repaid {t : Nat} (residue : t%4096=3474) :
    ∃ P Z H Q,
      (∀ i<5, orbit (X t) i<6*seed t) ∧
      Q81PureHighThree.Band (seed t) P ∧ Q81PureHighThree.Band (seed t) Z ∧
      9*seed t<H ∧ Q81PureHighThree.Band (seed t) Q ∧ Z<Q ∧ Q<P ∧
      Segment (X t) P 5 5 211 ∧ Segment P Z 3 5 49 ∧
      Segment Z H 1 1 1 ∧ Segment H Q 1 2 1 ∧
      Segment (seed t) Q 77 119 (3^10*B67+2^106*70505) ∧
      Q81RechargeBalance.Repaid (seed t) P Q 72 111 (3^5*B67+2^106*211) := by
  obtain ⟨big,above,cap,phase,origin⟩ := pivotHistory t
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  have xLower := Q81HardOrbit.pivot_large t
  have dyadic : X t%16384=8511 := by rw [xAffine t]; omega
  let A := (X t+1)/64
  have aBook : 2^(5+1)*A-1=X t := by dsimp only [A]; omega
  have aPos : 0<A := by dsimp only [A]; omega
  obtain ⟨_,run⟩ := FixedSourceRun.ones_prefix 5 A aPos
  rw [aBook] at run
  have part (i : Nat) (bounded : i≤5) :
      Segment (X t) (orbit (X t) i) i i (3^i-2^i) :=
    A2HalfAdaptive.ones_segment (X t) i xPos xOdd (fun k hk => run k (by omega))
  let P := orbit (X t) 5
  let Z := (6561*X t+7265)/1024
  let H := (19683*X t+22819)/2048
  let Q := (59049*X t+70505)/8192
  have toP : Segment (X t) P 5 5 211 := part 5 (by decide)
  have pBook : 32*P=243*X t+211 := toP.book
  have zBook : 1024*Z=6561*X t+7265 := by dsimp only [Z]; omega
  have hBook : 2048*H=19683*X t+22819 := by dsimp only [H]; omega
  have qBook : 8192*Q=59049*X t+70505 := by dsimp only [Q]; omega
  have zOdd : Z%2=1 := by dsimp only [Z]; omega
  have hOdd : H%2=1 := by dsimp only [H]; omega
  have qOdd : Q%2=1 := by dsimp only [Q]; omega
  have pure : Segment P Z 3 5 49 := compile_word [3,1,1]
    (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (by omega) zOdd (by simp [ValWord])
    (by change 32*Z=27*P+49; omega)
  have one : Segment Z H 1 1 1 := compile_word [1] (by omega) zOdd
    (by omega) hOdd (by simp [ValWord]) (by change 2*H=3*Z+1; omega)
  have two : Segment H Q 1 2 1 := compile_word [2] (by omega) hOdd
    (by omega) qOdd (by simp [ValWord]) (by change 4*Q=3*H+1; omega)
  have before : ∀ i<5, orbit (X t) i<6*seed t := by
    intro i time
    have book := (part i (by omega)).book
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with eq|eq|eq|eq|eq <;> subst i <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at book <;> omega
  have firstBand : Q81PureHighThree.Band (seed t) P := ⟨by omega,by omega⟩
  have zBand : Q81PureHighThree.Band (seed t) Z := ⟨by omega,by omega⟩
  have hHigh : 9*seed t<H := by omega
  have qBand : Q81PureHighThree.Band (seed t) Q := ⟨by omega,by omega⟩
  have main : Segment (seed t) P 72 111 (3^5*B67+2^106*211) := compose origin toP
  obtain ⟨tail,_,rank⟩ :=
    Q81RechargeBalance.short_then_one_two (by omega) main firstBand pure one two
  have whole : Segment (seed t) Q 77 119 (3^10*B67+2^106*70505) :=
    compose origin (compose toP tail)
  exact ⟨P,Z,H,Q,before,firstBand,zBand,hHigh,qBand,by omega,by omega,
    toP,pure,one,two,whole,rank⟩

end CollatzCharacterBridge.Q81RechargeWitness
