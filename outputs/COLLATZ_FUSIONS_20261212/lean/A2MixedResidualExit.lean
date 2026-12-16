import A2FirstCrossingChronology
import A2MixedWordSeparation

namespace CollatzCharacterBridge.A2MixedResidualExit

open A2Header (Physical physical_endpoint)
open StagedCylinder (Segment compose)
open A2FirstCrossingFusion (Paid HitsBelow reduce_first_crossing)
open A2FirstCrossingChronology (LaterResidual chronological_landing)

/-- A source within two real returns, strictly smaller than the original seed. -/
def ShallowPaid (N z : Nat) : Prop :=
  ∃ w d s C, 0<w ∧ w%2=1 ∧ w<N ∧ 0<d ∧ d≤2 ∧ Segment w z d s C

def TwoOnesGuard (N z : Nat) : Prop := z%9=8 ∧ 4*z<9*N+5

def NoCrossing (V horizon : Nat) : Prop := ∀ k, k≤horizon → V≤orbit V k

private theorem edge_shape {x j s y : Nat} (p : Physical x j s y) :
    (j=0 → x=y ∧ s=0) ∧
      (j=1 → 0<y ∧ y%2=1 ∧ 0<s ∧ 3*x+1=2^s*y) := by
  induction p with
  | refl x =>
    exact ⟨fun _ => ⟨rfl,rfl⟩, by omega⟩
  | edge hx hxo hy hyo ha hf =>
    exact ⟨by omega, fun _ => ⟨hy,hyo,ha,hf⟩⟩
  | @append x y z k s l t p q ihp ihq =>
    constructor
    · intro zero
      obtain ⟨xy,hs⟩ := ihp.1 (by omega)
      obtain ⟨yz,ht⟩ := ihq.1 (by omega)
      exact ⟨xy.trans yz, by omega⟩
    · intro one
      by_cases left : k=0
      · obtain ⟨xy,hs⟩ := ihp.1 left
        obtain ⟨hz,hzo,ht,hf⟩ := ihq.2 (by omega)
        simpa only [xy,hs,Nat.zero_add] using And.intro hz (And.intro hzo (And.intro ht hf))
      · obtain ⟨yz,ht⟩ := ihq.1 (by omega)
        obtain ⟨hy,hyo,hs,hf⟩ := ihp.2 (by omega)
        simpa only [yz,ht,Nat.add_zero] using And.intro hy (And.intro hyo (And.intro hs hf))

private theorem mul_le_of_exponent {x y a n : Nat} (hn : n≤a)
    (hf : 3*x+1=2^a*y) : 2^n*y≤3*x+1 := by
  rw [hf]
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) hn)

/-- The inverse of two valuation-one returns is an actual positive odd
source. Its book stays independent of the original history. -/
theorem two_ones_source {N z : Nat} (odd : z%2=1)
    (guard : TwoOnesGuard N z) :
    0<(4*z-5)/9 ∧ ((4*z-5)/9)%2=1 ∧ (4*z-5)/9<N ∧
      Segment ((4*z-5)/9) z 2 2 5 := by
  rcases guard with ⟨residue, height⟩
  let k := z/9
  let w := 4*k+3
  let y := 6*k+5
  have endForm : z=9*k+8 := by dsimp [k]; omega
  have sourceForm : (4*z-5)/9=w := by dsimp [w]; omega
  have admissible : 0<w ∧ w%2=1 ∧ w<N := by dsimp [w]; omega
  have py : 0<y ∧ y%2=1 := by dsimp [y]; omega
  have left : Segment w y 1 1 1 :=
    ⟨Physical.edge admissible.1 admissible.2.1 py.1 py.2 (by decide)
      (by dsimp [w,y]; omega), by dsimp [w,y]; omega⟩
  have right : Segment y z 1 1 1 :=
    ⟨Physical.edge py.1 py.2 (by omega) odd (by decide)
      (by dsimp [y]; omega), by dsimp [y]; omega⟩
  rw [sourceForm]
  exact ⟨admissible.1,admissible.2.1,admissible.2.2,compose left right⟩

/-- Above this historical pivot, no one-return source and no two-return
source with a valuation larger than one can be paid. -/
theorem shallow_paid_iff {N V z : Nat} (high : 3*N+1<2*V)
    (atLeast : V≤z) (odd : z%2=1) :
    ShallowPaid N z ↔ TwoOnesGuard N z := by
  constructor
  · rintro ⟨w,d,s,C,hw,hwo,lt,dp,ds,path⟩
    have casesD : d=1 ∨ d=2 := by omega
    rcases casesD with rfl | rfl
    · have edge := (edge_shape path.physical).2 rfl
      have bound := mul_le_of_exponent (n:=1) edge.2.2.1 edge.2.2.2
      omega
    · obtain ⟨a,b,_,left,right⟩ := A2PhysicalPrefix.physical_split path.physical
        (m:=1) (by decide)
      obtain ⟨_,_,ha,af⟩ := (edge_shape left).2 rfl
      obtain ⟨_,_,hb,bf⟩ := (edge_shape right).2 rfl
      have aone : a=1 := by
        by_cases h : a=1
        · exact h
        · have iy := mul_le_of_exponent (n:=2) (by omega) af
          have iz := mul_le_of_exponent (n:=1) hb bf
          omega
      have bone : b=1 := by
        by_cases h : b=1
        · exact h
        · have iy := mul_le_of_exponent (n:=1) ha af
          have iz := mul_le_of_exponent (n:=2) (by omega) bf
          omega
      rw [aone] at af
      rw [bone] at bf
      change 3*w+1=2*orbit w 1 at af
      change 3*orbit w 1+1=2*z at bf
      exact ⟨by omega,by omega⟩
  · intro guard
    obtain ⟨hw,ho,lt,seg⟩ := two_ones_source odd guard
    exact ⟨_,2,2,5,hw,ho,lt,by decide,by decide,seg⟩

theorem q177_pivot_high (t : Nat) :
    3*A2HalfAdaptive.seed t+1<
      2*P5CompensationMeetings.Affine.at A2HalfAdaptive.after t := by
  simp only [A2HalfAdaptive.seed,A2HalfAdaptive.after,P5CompensationMeetings.Affine.at]
  omega

private theorem paid_from_guard {N z j S B : Nat} (path : Segment N z j S B)
    (positive : 0<z) (odd : z%2=1) (guard : TwoOnesGuard N z) : Paid N := by
  obtain ⟨hw,ho,lt,src⟩ := two_ones_source odd guard
  exact Or.inr ⟨_,z,j,S,B,2,2,5,hw,ho,lt,positive,odd,path,src⟩

/-- With the first pair outside the supplied mixed run, test both physical
endpoints. The first crossing is cut from the original pivot, even when it
occurs before these two returns. The residual records precisely what the
tests at these endpoints could not pay. -/
theorem first_exit_gate {N V Q x y z j S B L σ C a b : Nat} {word : List Bool}
    (big : 1<N) (odd : V%2=1) (window : V<2*N+1)
    (origin : Segment N V j S B) (lead : Segment V Q L σ C)
    (run : A2MixedWordSeparation.Run word Q x)
    (first : Segment x y 1 a 1) (second : Segment y z 1 b 1)
    (_outside : ¬ (a=1 ∧ b=2) ∧ ¬ (a=2 ∧ b=1)) :
    Paid N ∨ LaterResidual N V j S B (L+2*word.length+2) ∨
      (NoCrossing V (L+2*word.length+2) ∧
        V≤y ∧ V≤z ∧ ¬TwoOnesGuard N y ∧ ¬TwoOnesGuard N z) := by
  classical
  let m := L+2*word.length
  have mixed := A2MixedWordSeparation.run_segment run
  have toY := compose (compose lead mixed) first
  have toZ := compose toY second
  change Segment V y (m+1) _ _ at toY
  change Segment V z (m+1+1) _ _ at toZ
  have iy := physical_endpoint toY.physical
  have iz := physical_endpoint toZ.physical
  obtain ⟨hy,hoy,_,_⟩ := (edge_shape first.physical).2 rfl
  obtain ⟨hz,hoz,_,_⟩ := (edge_shape second.physical).2 rfl
  by_cases crosses : HitsBelow V V (m+1+1)
  · have result := chronological_landing big odd window
      (reduce_first_crossing big odd window origin toZ crosses)
    have hm : m+1+1=L+2*word.length+2 := rfl
    rw [hm] at result
    exact result.elim Or.inl (fun residual => Or.inr (Or.inl residual))
  · have floor : NoCrossing V (m+1+1) := fun k hk =>
      Nat.le_of_not_gt (fun h => crosses ⟨k,hk,h⟩)
    have yfloor := floor (m+1) (Nat.le_succ _)
    have zfloor := floor (m+1+1) (Nat.le_refl _)
    rw [iy] at yfloor
    rw [iz] at zfloor
    by_cases gy : TwoOnesGuard N y
    · exact Or.inl (paid_from_guard (compose origin toY) hy hoy gy)
    by_cases gz : TwoOnesGuard N z
    · exact Or.inl (paid_from_guard (compose origin toZ) hz hoz gz)
    exact Or.inr (Or.inr ⟨floor,yfloor,zfloor,gy,gz⟩)

/-- At a high pivot, the residual excludes every depth-one and depth-two
paid source at both endpoints of this exit pair. -/
theorem first_exit_shallow_gate {N V Q x y z j S B L σ C a b : Nat} {word : List Bool}
    (big : 1<N) (odd : V%2=1) (window : V<2*N+1) (high : 3*N+1<2*V)
    (origin : Segment N V j S B) (lead : Segment V Q L σ C)
    (run : A2MixedWordSeparation.Run word Q x)
    (first : Segment x y 1 a 1) (second : Segment y z 1 b 1)
    (outside : ¬ (a=1 ∧ b=2) ∧ ¬ (a=2 ∧ b=1)) :
    Paid N ∨ LaterResidual N V j S B (L+2*word.length+2) ∨
      (NoCrossing V (L+2*word.length+2) ∧
        V≤y ∧ V≤z ∧ ¬ShallowPaid N y ∧ ¬ShallowPaid N z) := by
  rcases first_exit_gate big odd window origin lead run first second outside with
    paid | residual | ⟨floor,yfloor,zfloor,gy,gz⟩
  · exact Or.inl paid
  · exact Or.inr (Or.inl residual)
  · have hoy := ((edge_shape first.physical).2 rfl).2.1
    have hoz := ((edge_shape second.physical).2 rfl).2.1
    exact Or.inr (Or.inr ⟨floor,yfloor,zfloor,
      fun p => gy ((shallow_paid_iff high yfloor hoy).mp p),
      fun p => gz ((shallow_paid_iff high zfloor hoz).mp p)⟩)

end CollatzCharacterBridge.A2MixedResidualExit
