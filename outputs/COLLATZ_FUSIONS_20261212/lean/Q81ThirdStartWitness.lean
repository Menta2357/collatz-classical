import Q81PaidThirdStart
import Q81HardOrbit

namespace CollatzCharacterBridge.Q81ThirdStartWitness

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X B67 pivotHistory xAffine)
open Front4bRowC7 (seed)
open A2SecondSwitchWordCompiler (ValWord compile_word)

set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

/-- On this infinite actual cylinder, the enlarged source is affordable
even though the half-source is too high and the terminal exceeds 4N. -/
theorem firstOverflowPaid {t : Nat} (residue : t%65536=44118) :
    ∃ Z V W Q,
      (∀ i<6, orbit (X t) i<6*seed t) ∧ 6*seed t≤Z ∧ Z<8*seed t ∧
      2*seed t+1≤V ∧ V%3=2 ∧ Q81PaidThirdStart.source V<seed t ∧
      9*seed t<W ∧ 4*seed t<Q ∧ Segment (X t) Z 6 7 745 ∧ Segment Z V 1 3 1 ∧
      Segment V W 4 4 65 ∧ Segment W Q 1 3 1 ∧
      Segment (seed t) Q 79 123 (3^12*B67+2^106*790273) ∧
      Segment (Q81PaidThirdStart.source V) Q 6 7 697 ∧ A2CertifiedLanding.PaidMeeting (seed t) := by
  obtain ⟨big,above,cap,phase,origin⟩ := pivotHistory t
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  have xBound := Q81HardOrbit.pivot_large t
  have dyadic : X t%262144=35823 := by rw [xAffine t]; omega
  let Z := (729*X t+745)/128
  let V := (2187*X t+2363)/1024
  let A := (X t+1)/16
  have aBook : 2^(3+1)*A-1=X t := by dsimp only [A]; omega
  have aPos : 0<A := by dsimp only [A]; omega
  obtain ⟨aEnd,aRun⟩ := FixedSourceRun.ones_prefix 3 A aPos
  rw [aBook] at aEnd aRun
  have first (j : Nat) (hj : j≤3) :
      Segment (X t) (orbit (X t) j) j j (3^j-2^j) :=
    A2HalfAdaptive.ones_segment (X t) j xPos xOdd (fun i hi => aRun i (by omega))
  let B := (81*X t+65)/32
  let C := (243*X t+227)/64
  have bookB : 32*B=81*X t+65 := by dsimp only [B]; omega
  have bookC : 64*C=243*X t+227 := by dsimp only [C]; omega
  have bookZ : 128*Z=729*X t+745 := by dsimp only [Z]; omega
  have eightV : 8*V=3*Z+1 := by dsimp only [V,Z]; omega
  have book3 : 8*orbit (X t) 3=27*X t+19 := (first 3 (by decide)).book
  have toB : Segment (orbit (X t) 3) B 1 2 1 := compile_word [2]
    (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (by omega) (by dsimp only [B]; omega)
    (by simp [ValWord]) (by change 4*B=3*orbit (X t) 3+1; omega)
  have toC : Segment B C 1 1 1 := compile_word [1] (by omega) (by dsimp only [B]; omega)
    (by omega) (by dsimp only [C]; omega) (by simp [ValWord])
    (by change 2*C=3*B+1; omega)
  have toZstep : Segment C Z 1 1 1 := compile_word [1]
    (by omega) (by dsimp only [C]; omega) (by omega) (by dsimp only [Z]; omega)
    (by simp [ValWord]) (by change 2*Z=3*C+1; omega)
  have cuts4 : Segment (X t) B 4 5 65 := compose (first 3 (by decide)) toB
  have cuts5 : Segment (X t) C 5 6 227 := compose cuts4 toC
  have toZ : Segment (X t) Z 6 7 745 := compose cuts5 toZstep
  have before : ∀ i<6, orbit (X t) i<6*seed t := by
    intro i time
    by_cases small : i≤3
    · have h := (first i small).book
      have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases choices with h0|h1|h2|h3 <;> subst i <;>
        simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at h <;> omega
    by_cases fourth : i=4
    · subst i; rw [A2Header.physical_endpoint cuts4.physical]; omega
    · rw [show i=5 by omega,A2Header.physical_endpoint cuts5.physical]; omega
  have high : 6*seed t≤Z := by omega
  have zCap : Z<8*seed t := by omega
  have vHigh : 2*seed t+1≤V := by omega
  have vPhase : V%3=2 := by omega
  have vOdd : V%2=1 := by dsimp only [V]; omega
  have toV : Segment Z V 1 3 1 := compile_word [3] (by omega) (by dsimp only [Z]; omega)
    (by omega) vOdd (by simp [ValWord]) eightV
  let h := (V+1)/32
  have hBook : 2^(4+1)*h-1=V := by dsimp only [h,V]; omega
  have hPos : 0<h := by dsimp only [h]; omega
  obtain ⟨hitW,run⟩ := FixedSourceRun.ones_prefix 4 h hPos
  rw [hBook] at hitW run
  let W := orbit V 4
  let Q := (531441*X t+790273)/131072
  have toW : Segment V W 4 4 65 := A2HalfAdaptive.ones_segment V 4 (by omega) vOdd run
  have wBook : 16*W=81*V+65 := toW.book
  have qBook : 131072*Q=531441*X t+790273 := by dsimp only [Q]; omega
  have toQ : Segment W Q 1 3 1 := compile_word [3] (orbit_pos _ (by omega : 0<V) _)
    (orbit_odd _ vOdd _) (by omega) (by dsimp only [Q]; omega) (by simp [ValWord])
    (by change 8*Q=3*W+1; omega)
  have realQ : orbit V 5=Q := by
    rw [show (5:Nat)=4+1 by decide,orbit_add]
    exact A2Header.physical_endpoint toQ.physical
  have last : Segment (orbit V 4) (orbit V 5) 1 3 1 := by rwa [realQ]
  have atV := compose (compose origin toZ) toV
  obtain ⟨_,_,below,_,sourcePath,paid⟩ := Q81PaidThirdStart.priced_run (r:=3)
    atV (by omega) vOdd vPhase (by omega) run (by decide) last
  rw [realQ] at sourcePath
  have whole : Segment (seed t) Q 79 123 (3^12*B67+2^106*790273) :=
    compose origin (compose (compose (compose toZ toV) toW) toQ)
  exact ⟨Z,V,W,Q,before,high,zCap,vHigh,vPhase,below,by omega,by omega,
    toZ,toV,toW,toQ,whole,sourcePath,paid⟩

end CollatzCharacterBridge.Q81ThirdStartWitness
