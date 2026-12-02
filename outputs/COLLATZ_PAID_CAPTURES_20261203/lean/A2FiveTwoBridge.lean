import A2HalfAdaptive
import A2FiveTwo

namespace CollatzCharacterBridge.A2FiveTwoBridge

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open P5R3S5 (transport)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

abbrev N (t : Nat) : Nat := A2HalfAdaptive.seed t
abbrev V (t : Nat) : Nat := A2HalfAdaptive.after.at t
abbrev X (t k : Nat) : Nat := orbit (V t) (k+2)
abbrev Y (t k : Nat) : Nat := orbit (V t) (k+3)
abbrev Z (t k : Nat) : Nat := step (Y t k)

def source (k d : Nat) : Nat := 2^(k+1)*d-1
def sourceEnd (k d : Nat) : Nat := (3*(3^k*d)-1)/2
def originalHeadCost (k : Nat) : Nat :=
  3^(k+3)*A2HalfAdaptive.beta46+(3*(3^(k+2)-2^(k+2))+2^(k+2))*2^72
def sourceHeadCost (k : Nat) : Nat := 3*(3^k-2^k)+2^k

/-- The physical first rupture fixes the odd cofactor of the whole run. -/
theorem reserve_of_ones_two {x r : Nat} (odd : x%2=1) (run : Ones x r)
    (two : 3*orbit x r+1=4*orbit x (r+1)) :
    ∃ d : Nat, 0<d ∧ d%2=1 ∧ x+1=2^(r+1)*d := by
  let d := oddPart (x+1)
  have ⟨hd,hdo⟩ := oddPart_pos_and_odd (x+1) (by omega)
  obtain ⟨a,ha⟩ := oddPart_factor (x+1) (by omega)
  change 0<d at hd
  change d%2=1 at hdo
  change x+1=2^a*d at ha
  have apos : 0<a := by
    by_cases zero : a=0
    · rw [zero,Nat.pow_zero,Nat.one_mul] at ha
      omega
    · omega
  let p := a-1
  have shape : a=p+1 := by dsimp only [p]; omega
  have form : x=2^(p+1)*d-1 := by rw [shape] at ha; omega
  have pref := FixedSourceRun.ones_prefix p d hd
  rw [←form] at pref
  have prodOdd : (3^p*d)%2=1 := by simp [Nat.mul_mod,Nat.pow_mod,hdo]
  have phase : orbit x p%4=1 := by
    rw [pref.1,Nat.mul_assoc]
    omega
  have finishTwo := orbit_odd x odd (r+1)
  have eq : r=p := by
    rcases Nat.lt_trichotomy r p with h | h | h
    · have e := pref.2 r h
      omega
    · exact h
    · have e := run p h
      have last := orbit_odd x odd (p+1)
      omega
  exact ⟨d,hd,hdo,by rw [eq,←shape]; exact ha⟩

theorem quarter_histories (t k d : Nat) (hd : 0<d)
    (reserve : V t+1=2^(k+3)*d) (two : 3*X t k+1=4*Y t k) :
    (0<source k d ∧ (source k d)%2=1 ∧ source k d<N t) ∧
    source k d=(V t-3)/4 ∧ Y t k=9*sourceEnd k d+4 ∧
    Segment (N t) (Y t k) (k+49) (k+76) (originalHeadCost k) ∧
    Segment (source k d) (sourceEnd k d) (k+1) (k+2) (sourceHeadCost k) := by
  have bounds := A2HalfAdaptive.entry_bounds t
  let A := 3^k*d
  let M := 2^k*d
  have ha : 0<A := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have hm : 0<M := Nat.mul_pos (Nat.pow_pos (by decide)) hd
  have scaleV : V t+1=8*M := by
    rw [reserve,Nat.pow_add 2 k 3]
    change (2^k*8)*d=8*(2^k*d)
    ac_rfl
  have srcForm : source k d=2*M-1 := by
    simp only [source,M,Nat.pow_succ]
    congr 1
    ac_rfl
  have height : V t<2*N t+1 := bounds.2.2
  have paid : 0<source k d ∧ (source k d)%2=1 ∧ source k d<N t := by
    rw [srcForm]
    omega
  have sourceEq : source k d=(V t-3)/4 := by rw [srcForm]; omega
  have rep : V t=2^(k+2+1)*d-1 := by rw [show k+2+1=k+3 by omega]; omega
  have origRun := FixedSourceRun.ones_prefix (k+2) d hd
  rw [←rep] at origRun
  have scaleX : 2*3^(k+2)*d=18*A := by
    rw [Nat.pow_add 3 k 2]
    change 2*(3^k*9)*d=(2*9)*(3^k*d)
    ac_rfl
  have xForm : X t k=18*A-1 := origRun.1.trans (congrArg (fun n : Nat => n-1) scaleX)
  have yOdd : Y t k%2=1 := orbit_odd (V t) bounds.2.1 (k+3)
  have yRel : 4*Y t k=54*A-2 := by rw [xForm] at two; omega
  have phase : A%4=1 := by omega
  have srcRun := FixedSourceRun.ones_prefix k d hd
  change orbit (source k d) k=2*3^k*d-1 ∧ Ones (source k d) k at srcRun
  have srcEnd : orbit (source k d) k=2*A-1 := by
    rw [srcRun.1,Nat.mul_assoc]
  have ssForm : sourceEnd k d=(3*A-1)/2 := rfl
  have ssPos : 0<sourceEnd k d := by rw [ssForm]; omega
  have ssOdd : sourceEnd k d%2=1 := by rw [ssForm]; omega
  have ssFactor : 3*orbit (source k d) k+1=4*sourceEnd k d := by
    rw [srcEnd,ssForm]
    omega
  have pair : Y t k=9*sourceEnd k d+4 := by rw [ssForm]; omega
  have oRun := A2HalfAdaptive.ones_segment (V t) (k+2) bounds.1 bounds.2.1 origRun.2
  have oTwo : Segment (X t k) (Y t k) 1 2 1 :=
    P5R3S5.step_segment (X t k) 2 (orbit_pos (V t) bounds.1 (k+2))
      (orbit_odd (V t) bounds.2.1 (k+2)) (by decide) two
  have oLocal := compose oRun oTwo
  have oFull := transport (A2HalfAdaptive.entry t) oLocal
  have sRun := A2HalfAdaptive.ones_segment (source k d) k paid.1 paid.2.1 srcRun.2
  have sTwo : Segment (orbit (source k d) k) (sourceEnd k d) 1 2 1 :=
    ⟨A2Header.Physical.edge (orbit_pos _ paid.1 k) (orbit_odd _ paid.2.1 k)
      ssPos ssOdd (by decide) ssFactor, ssFactor.symm⟩
  refine ⟨paid,sourceEq,pair,?_,?_⟩
  · simpa only [show 46+(k+2+1)=k+49 by omega, show 72+(k+2+2)=k+76 by omega,
      show k+2+1=k+3 by omega,Nat.pow_one,Nat.mul_one,originalHeadCost] using oFull
  · simpa only [Nat.pow_one,Nat.mul_one,sourceHeadCost] using compose sRun sTwo

theorem q177_histories (t k d h : Nat) (hd : 0<d)
    (reserve : V t+1=2^(k+3)*d) (two : 3*X t k+1=4*Y t k)
    (five : 3*Y t k+1=32*Z t k) (run : Ones (Z t k) h)
    (laterTwo : 3*orbit (Z t k) h+1=4*orbit (Z t k) (h+1)) :
    ∃ β, 0<β ∧
      Segment (N t) (orbit (Z t k) (h+2)) (k+49+(h+3)) (k+76+(h+7+β))
        (3^(h+3)*originalHeadCost k+A2FiveTwo.originalCost h*2^(k+76)) ∧
      Segment (source k d) (orbit (Z t k) (h+2)) (k+1+(h+5)) (k+2+(h+7+β))
        (3^(h+5)*sourceHeadCost k+A2FiveTwo.sourceCost h*2^(k+2)) := by
  obtain ⟨_,_,pair,original,smaller⟩ := quarter_histories t k d hd reserve two
  exact A2FiveTwo.historical_meeting original smaller pair five run laterTwo

/-- Only physical guards on the original trajectory are required.
The quarter source, its payment and both histories are derived. -/
theorem q177_closes_under_IH (t k h : Nat)
    (firstRun : Ones (V t) (k+2)) (two : 3*X t k+1=4*Y t k)
    (five : 3*Y t k+1=32*Z t k) (run : Ones (Z t k) h)
    (laterTwo : 3*orbit (Z t k) h+1=4*orbit (Z t k) (h+1))
    (IH : ∀ w : Nat, 0<w → w%2=1 → w<N t → ∃ i, orbit w i=1) :
    ∃ i, orbit (N t) i=1 := by
  obtain ⟨d,hd,_,reserve⟩ := reserve_of_ones_two (A2HalfAdaptive.entry_bounds t).2.1 firstRun two
  obtain ⟨paid,_,pair,original,smaller⟩ := quarter_histories t k d hd reserve two
  exact A2FiveTwo.closes_under_IH original smaller paid pair five run laterTwo IH

end CollatzCharacterBridge.A2FiveTwoBridge
