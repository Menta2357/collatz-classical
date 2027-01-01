import Front4bMarkedShadow
import A2SecondOne
import A2CertifiedLanding

namespace CollatzCharacterBridge.Front4bAM2RowZero

open A2CertifiedLanding (Descended PaidMeeting reduce_window_certified)
open A2BoundedReducer (RemainingBelow remaining_strict)
open A2Header (physical_endpoint)
open A2SecondSwitchWordCompiler (compile_word)
open StagedCylinder (Segment compose)

def entryCut (q : Nat) : Nat := 24571+2^17*q
def lowCut (q : Nat) : Nat := 22141+118098*q
def entryCost : Nat := 13950315980682469370822101216318424177
def cutCost : Nat := 3^10*entryCost+2^119*139597
def afterCost : Nat := 3*cutCost+2^135

private theorem entryBits (q : Nat) : 0<entryCut q ∧ (entryCut q)%2=1 := by
  change 0<24571+131072*q ∧ (24571+131072*q)%2=1
  omega

private theorem lowBits (q : Nat) : 1<lowCut q ∧ (lowCut q)%2=1 := by
  unfold lowCut
  omega

private theorem extendStep {N X j S B a : Nat} (past : Segment N X j S B)
    (positive : 0<X) (odd : X%2=1) (ha : 1≤a) (factor : 3*X+1=2^a*step X) :
    Segment N (step X) (j+1) (S+a) (3*B+2^S) := by
  simpa only [Nat.pow_one,Nat.mul_one] using
    compose past (P5R3S5.step_segment X a positive odd ha factor)

/-- The four A pairs and two twos at the end realize exactly AM,(2). -/
theorem amTwo (q : Nat) : Segment (entryCut q) (lowCut q) 10 16 139597 := by
  have book : 65536*lowCut q=59049*entryCut q+139597 := by
    change 65536*(22141+118098*q)=59049*(24571+131072*q)+139597
    omega
  exact compile_word [1,2,1,2,1,2,1,2,2,2]
    (entryBits q).1 (entryBits q).2 (by have h := (lowBits q).1; omega) (lowBits q).2
    (by intro a ha; simp at ha; omega) book

theorem lowCutHistory {N q : Nat} (past : Segment N (entryCut q) 76 119 entryCost) :
    Segment N (lowCut q) 86 135 cutCost := compose past (amTwo q)

theorem lowCutBelowEntry (q : Nat) : lowCut q<entryCut q := by
  change 22141+118098*q<24571+131072*q
  omega

theorem lowCutPrice {N q : Nat} (large : 4831≤N) (past : Segment N (entryCut q) 76 119 entryCost) :
    2*lowCut q<5*N := by
  have height := Front4bMarkedShadow.heightOfE1Entry large (Or.inl past)
  have book : 65536*lowCut q=59049*entryCut q+139597 := (amTwo q).book
  omega

/-- A high next valuation gives a physical strict descent at T87. -/
theorem afterHigh {N q a : Nat} (large : 4831≤N)
    (past : Segment N (entryCut q) 76 119 entryCost) (high : 3≤a)
    (factor : 3*lowCut q+1=2^a*step (lowCut q)) :
    step (lowCut q)<N ∧ Segment N (step (lowCut q)) 87 (135+a) afterCost := by
  have power : (8:Nat)≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) high
  have smaller := Nat.mul_le_mul_right (step (lowCut q)) power
  rw [←factor] at smaller
  have price := lowCutPrice large past
  have bits := lowBits q
  exact ⟨by omega, extendStep (lowCutHistory past) (by omega) bits.2 (by omega) factor⟩

/-- The next physical two reaches the ambient A2 window below the old pivot. -/
theorem afterTwo {N q : Nat} (large : 4831≤N)
    (past : Segment N (entryCut q) 76 119 entryCost)
    (factor : 3*lowCut q+1=4*step (lowCut q)) :
    Segment N (step (lowCut q)) 87 137 afterCost ∧
      (Descended N ∨ PaidMeeting N ∨ RemainingBelow N (entryCut q)) := by
  have price := lowCutPrice large past
  have bits := lowBits q
  have drop := lowCutBelowEntry q
  have whole : Segment N (step (lowCut q)) 87 137 afterCost :=
    extendStep (a:=2) (lowCutHistory past) (by omega) bits.2 (by decide) factor
  have window : step (lowCut q)<2*N+1 := by omega
  have outcome := reduce_window_certified (by omega) whole (step_pos _) (step_odd _) window
  refine ⟨whole, ?_⟩
  rcases outcome with descent | paid | residual
  · exact Or.inl descent
  · exact Or.inr (Or.inl paid)
  · exact Or.inr (Or.inr (remaining_strict residual (by omega)))

/-- An actual one followed by b at least three pays a one-return external source. -/
theorem afterOneHigh {N q b : Nat} (large : 4831≤N)
    (past : Segment N (entryCut q) 76 119 entryCost) (high : 3≤b)
    (one : 3*lowCut q+1=2*step (lowCut q))
    (rupture : 3*step (lowCut q)+1=2^b*step (step (lowCut q))) :
    let H := step (lowCut q)
    let w := (H-1)/4
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment N (step H) 88 (136+b) (3*afterCost+2^136) ∧
      Segment w (step H) 1 (b-2) 1 ∧ PaidMeeting N := by
  dsimp only
  have bits := lowBits q
  have oneHistory : Segment N (step (lowCut q)) 87 136 afterCost :=
    extendStep (a:=1) (lowCutHistory past) (by omega) bits.2 (by decide) one
  have price := lowCutPrice large past
  have height : step (lowCut q)<4*N+1 := by omega
  obtain ⟨wp,wo,wl,original,source,_⟩ := A2SecondOne.quarter_capture oneHistory height high rupture
  exact ⟨wp,wo,wl,original,source,⟨_,_,_,_,_,_,_,_,wp,wo,wl,step_pos _,step_odd _,original,source⟩⟩

def reentryIndex (t : Nat) : Nat := 661845+2^21*t
def renewedIndex (t : Nat) : Nat := 503156+3^13*t

private theorem coordinates {q : Nat} (residue : (3+16*q)%2^25=10589523) :
    ∃ t, q=reentryIndex t := by
  have split := Nat.mod_add_div (3+16*q) (2^25)
  rw [residue] at split
  refine ⟨(3+16*q)/2^25,?_⟩
  change 10589523+33554432*((3+16*q)/33554432)=3+16*q at split
  change q=661845+2097152*((3+16*q)/33554432)
  omega

/-- The physical word AM,(2),(1,1,3) returns to the same entry congruence. -/
theorem reentryWord (t : Nat) :
    Segment (entryCut (reentryIndex t)) (entryCut (renewedIndex t)) 13 21 5014303 := by
  have book : 2097152*entryCut (renewedIndex t)=1594323*entryCut (reentryIndex t)+5014303 := by
    change 2097152*(24571+131072*(503156+1594323*t))=
      1594323*(24571+131072*(661845+2097152*t))+5014303
    omega
  exact compile_word [1,2,1,2,1,2,1,2,2,2,1,1,3]
    (entryBits _).1 (entryBits _).2 (entryBits _).1 (entryBits _).2
    (by intro a ha; simp at ha; omega) book

/-- A payment or a rank-decreasing return to the same physical entrance domain. -/
theorem repeatableReentry {N q j S B : Nat} (height : 4*entryCut q<11*N)
    (past : Segment N (entryCut q) j S B) (residue : (3+16*q)%2^25=10589523) :
    ∃ q', let W := entryCut q'
      Segment (entryCut q) W 13 21 5014303 ∧
      Segment N W (j+13) (S+21) (3^13*B+2^S*5014303) ∧
      256*(W+5)=3^13*(3+16*q)+919 ∧ W<entryCut q ∧
      (Descended N ∨ (N≤W ∧ 4*W<11*N ∧ W-N<entryCut q-N)) := by
  obtain ⟨t,rfl⟩ := coordinates residue
  let q' := renewedIndex t
  let W := entryCut q'
  have path := reentryWord t
  have full := compose past path
  have book : 2097152*W=1594323*entryCut (reentryIndex t)+5014303 := path.book
  have shifted : 256*(W+5)=3^13*(3+16*reentryIndex t)+919 := by
    have x : entryCut (reentryIndex t)+5=8192*(3+16*reentryIndex t) := by
      change 24571+131072*reentryIndex t+5=8192*(3+16*reentryIndex t)
      omega
    change 256*(W+5)=1594323*(3+16*reentryIndex t)+919
    omega
  have floor : 10≤entryCut (reentryIndex t) := by have h := entryBits (reentryIndex t); unfold entryCut at h ⊢; omega
  have lower : W<entryCut (reentryIndex t) := by omega
  refine ⟨q',path,full,shifted,lower,?_⟩
  by_cases below : W<N
  · exact Or.inl ⟨W,_,_,_,(entryBits q').1,(entryBits q').2,below,full⟩
  · have above : N≤W := by omega
    exact Or.inr ⟨above,by omega,Nat.sub_lt_sub_right above lower⟩

end CollatzCharacterBridge.Front4bAM2RowZero

#print axioms CollatzCharacterBridge.Front4bAM2RowZero.amTwo
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.lowCutHistory
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.lowCutBelowEntry
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.lowCutPrice
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.afterHigh
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.afterTwo
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.afterOneHigh
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.reentryWord
#print axioms CollatzCharacterBridge.Front4bAM2RowZero.repeatableReentry
