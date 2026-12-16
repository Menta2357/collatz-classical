import Q81WideActivation
import Q81HighThreeCapture

namespace CollatzCharacterBridge.Q81SharpActivation

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory)
open Q81PhaseThreeInjective (LimitedEdge Follows)
open Q81WideActivation (Inside OpenEvent capacity localBook)
open Q81ProtectedActivation (Lower)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2CertifiedLanding (PaidMeeting)
open A2FirstCrossingFusion (Paid)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

private abbrev cut (t k : Nat) : Nat := orbit (X t) k

/-- A physical first overflow at six times the same seed. -/
def Overflow (t limit : Nat) : Prop :=
  ∃ k S C, k+1≤limit ∧ (∀ i≤k, Inside t (cut t i)) ∧ Follows LimitedEdge (X t) k ∧
    6*seed t≤cut t (k+1) ∧ cut t (k+1)<9*seed t ∧
    Segment (X t) (cut t k) k S C ∧ Segment (cut t k) (cut t (k+1)) 1 1 1 ∧
    Segment (seed t) (cut t (k+1)) (67+k+1) (106+S+1)
      (3*(3^k*B67+2^106*C)+2^(106+S))

/-- The outstanding valuation-three connector is (2,1,1,3)
through V, with its local book (4,7,103). -/
def HardThree (t limit : Nat) : Prop :=
  ∃ i S C, i+4≤limit ∧ (∀ j≤i+3, Inside t (cut t j)) ∧
    Follows LimitedEdge (X t) (i+3) ∧ 4*seed t≤cut t (i+3) ∧
    cut t (i+3)%9=8 ∧ 2*seed t+1≤cut t (i+1) ∧ 3*cut t (i+1)<8*seed t ∧
    Segment (X t) (cut t i) i S C ∧
    Segment (cut t i) (cut t (i+1)) 1 2 1 ∧
    Segment (cut t (i+1)) (cut t (i+3)) 2 2 5 ∧
    Segment (cut t (i+3)) (cut t (i+4)) 1 3 1 ∧
    Segment (cut t i) (cut t (i+4)) 4 7 103 ∧
    Segment (seed t) (cut t (i+4)) (67+i+4) (106+S+7)
      (81*(3^i*B67+2^106*C)+2^(106+S)*103)

private theorem before8 {N y z : Nat} (large : 32≤N) (yCap : y<6*N)
    (zHigh : 4*N≤z) (phase : z%9=8) (edge : LimitedEdge y z) :
    2*z=3*y+1 := by
  rcases edge with one|two|⟨_,three⟩ <;> omega

private theorem beforeOne {N u y z : Nat} (cap : u<6*N)
    (height : 4*N≤z) (phase : z%9=8) (one : 2*z=3*y+1) (edge : LimitedEdge u y) :
    2*y=3*u+1 := by
  rcases edge with next|next|⟨_,next⟩ <;> omega

private theorem pivotPhase (t : Nat) : X t%3=1 := by
  rw [Front4bQ81C7Next.xAffine t]
  omega

private theorem twoBefore {t k : Nat} (inBand : ∀ i≤k, Inside t (cut t i))
    (trace : Follows LimitedEdge (X t) k) (high : 4*seed t≤cut t k)
    (phase : cut t k%9=8) :
    ∃ i, i+2=k ∧ Segment (cut t i) (cut t k) 2 2 5 := by
  obtain ⟨big,above,cap,xp,_⟩ := pivotHistory t
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  cases k with
  | zero =>
    change 4*seed t≤X t at high
    omega
  | succ j =>
    have prev := trace j (by omega)
    have one : 2*cut t (j+1)=3*cut t j+1 :=
      before8 (by omega) (inBand j (by omega)).2 high phase prev
    cases j with
    | zero =>
      change 2*cut t 1=3*X t+1 at one
      change 4*seed t≤cut t 1 at high
      omega
    | succ i =>
      change 2*cut t (i+2)=3*cut t (i+1)+1 at one
      change 4*seed t≤cut t (i+2) at high
      change cut t (i+2)%9=8 at phase
      have head := trace i (by omega)
      have first : 2*cut t (i+1)=3*cut t i+1 :=
        beforeOne (inBand i (by omega)).2 high phase one head
      have book : 4*cut t (i+2)=9*cut t i+5 := by omega
      exact ⟨i,rfl,compile_word [1,1] (orbit_pos _ xPos _) (orbit_odd _ xOdd _)
        (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (by simp [ValWord]) book⟩

private theorem resolveThree {t k limit : Nat} (bound : k+1≤limit)
    (inBand : ∀ i≤k, Inside t (cut t i)) (trace : Follows LimitedEdge (X t) k)
    (high : 4*seed t≤cut t k) (phase : cut t k%9=8)
    (last : Segment (cut t k) (cut t (k+1)) 1 3 1) : PaidMeeting (seed t) ∨ HardThree t limit := by
  obtain ⟨i,rfl,pair⟩ := twoBefore inBand trace high phase
  obtain ⟨large,above,cap,xPhase,origin⟩ := pivotHistory t
  let V := cut t i
  have vh : 3*V<8*seed t := by
    have top := (inBand (i+2) (by omega)).2
    have book : 4*cut t (i+2)=9*V+5 := pair.book
    omega
  obtain ⟨SV,CV,pastV⟩ := localBook t i
  have histV := compose origin pastV
  by_cases small : V<2*seed t+1
  · exact Or.inl ((Q81HighThreeCapture.two_ones_half histV pair last small).2.2.2.2.2)
  by_cases phaseV : V%3=2
  · have height : V<3*seed t+2 := by omega
    exact Or.inl ((Q81HighThreeCapture.phaseTwoPaid (V:=V) histV pair last phaseV height).2.2.2.2.2)
  have ipos : 0<i := by
    by_cases zero : i=0
    · subst i
      change ¬X t<2*seed t+1 at small
      omega
    · omega
  let j := i-1
  have ji : j+1=i := by dsimp only [j]; omega
  have prev := trace j (by omega)
  rw [ji] at prev
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  obtain ⟨R,C,past⟩ := localBook t j
  have hist := compose origin past
  rcases prev with one|two|⟨_,three⟩
  · have oneStep : Segment (cut t j) V 1 1 1 := compile_word [1]
      (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (orbit_pos _ xPos _) (orbit_odd _ xOdd _)
      (by simp [ValWord]) one
    have triple : Segment (cut t j) (cut t (i+2)) 3 3 19 := compose oneStep pair
    exact Or.inl ((Q81HighThreeCapture.three_ones hist triple last (inBand (i+2) (by omega)).2).2.2.2.2.2)
  · have dose : Segment (cut t j) V 1 2 1 := compile_word [2]
      (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (orbit_pos _ xPos _) (orbit_odd _ xOdd _)
      (by simp [ValWord]) two
    have tail : Segment (cut t j) (cut t (i+3)) 4 7 103 := compose (compose dose pair) last
    refine Or.inr ⟨j,R,C,by omega,?_,?_,?_,?_,?_,?_,past,?_,?_,?_,?_,?_⟩
    · intro l hl
      exact inBand l (by omega)
    · intro l hl
      exact trace l (by omega)
    · rwa [show j+3=i+2 by omega]
    · rwa [show j+3=i+2 by omega]
    · rw [ji]; exact Nat.le_of_not_gt small
    · rwa [ji]
    · rwa [ji]
    · rwa [ji,show j+3=i+2 by omega]
    · rwa [show j+3=i+2 by omega,show j+4=i+3 by omega]
    · rwa [show j+4=i+3 by omega]
    · rw [show j+4=i+3 by omega]
      exact compose hist tail
  · have actual : 8*V=3*cut t j+1 := three
    omega

theorem sharpen {t limit : Nat} (event : OpenEvent t limit) :
    PaidMeeting (seed t) ∨ Overflow t limit ∨ HardThree t limit := by
  obtain ⟨k,S,C,a,bnd,history,trace,split,pre,last,full⟩ := event
  rcases split with ⟨one,high,cap⟩|⟨three,hi,phase⟩
  · subst a
    exact Or.inr (Or.inl ⟨k,S,C,bnd,history,trace,high,cap,pre,last,full⟩)
  · subst a
    rcases resolveThree bnd history trace hi phase last with paid|residual
    · exact Or.inl paid
    · exact Or.inr (Or.inr residual)

/-- Every fixed seed has a paid outcome, a strict cut, an actual
upper escape, or the one remaining tagged four-edge connector. -/
theorem sharp_activation (t : Nat) :
    Paid (seed t) ∨ Lower t (capacity t+1) ∨ Overflow t (capacity t+1) ∨
      HardThree t (capacity t+1) := by
  rcases Q81WideActivation.wide_activation t with paid|lower|event
  · exact Or.inl paid
  · exact Or.inr (Or.inl lower)
  · rcases sharpen event with extra|residual
    · exact Or.inl (Or.inr extra)
    · exact Or.inr (Or.inr residual)

end CollatzCharacterBridge.Q81SharpActivation
