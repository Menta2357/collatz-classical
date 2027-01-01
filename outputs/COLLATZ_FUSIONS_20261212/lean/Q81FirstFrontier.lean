import B8ExactBalance
import Front4bQ81C7Next

namespace CollatzCharacterBridge.Q81FirstFrontier

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2FirstCrossingFusion (Paid)
open Front4bB8Weak (Outcome consumeUnderThree)

set_option maxHeartbeats 850000
set_option maxRecDepth 14000

def Inside (t y : Nat) : Prop := X t≤y ∧ y<2*seed t

def Shape (y k S C : Nat) : Prop :=
  (k=2 ∧ S=2 ∧ C=5 ∧ y%9=8) ∨
  (k=4 ∧ S=5 ∧ C=85 ∧ y%9=8) ∨
  (k=5 ∧ S=7 ∧ C=319 ∧ y%9=2)

def FirstUpper (t : Nat) : Prop :=
  ∃ y k S C, 2*seed t≤y ∧ y<3*seed t ∧ y%2=1 ∧ Shape y k S C ∧
    (∀ i<k, Inside t (orbit (X t) i)) ∧ Segment (X t) y k S C ∧
    Segment (seed t) y (67+k) (106+S) (3^k*B67+2^106*C)

def Lower (t : Nat) : Prop :=
  ∃ y k S C, 0<k ∧ k≤5 ∧ y<X t ∧ B8ExactBalance.covers (X t) k S C ∧
    Segment (X t) y k S C ∧
    Segment (seed t) y (67+k) (106+S) (3^k*B67+2^106*C) ∧ Outcome (seed t) (X t)

private theorem bits {x y k S C : Nat} (tail : Segment x y k S C) (live : 0<k) :
    0<y ∧ y%2=1 := by
  have terminal := A2Header.physical_endpoint tail.physical
  rw [show k=k-1+1 by omega,orbit_add] at terminal
  rw [←terminal]
  exact ⟨step_pos _,step_odd _⟩

private theorem next {x : Nat} (positive : 0<x) (odd : x%2=1) :
    ∃ a, 1≤a ∧ Segment x (step x) 1 a 1 := by
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor x odd
  exact ⟨a,live,P5R3S5.step_segment x a positive odd live factor⟩

private theorem attach {x y z k S C a : Nat} (lead : Segment x y k S C)
    (last : Segment y z 1 a 1) :
    Segment x z (k+1) (S+a) (3*C+2^S) := by
  simpa only [Nat.pow_one,Nat.mul_one] using compose lead last

private theorem scale {x y k S C s : Nat} (tail : Segment x y k S C) (hs : s≤S) :
    2^s*y≤3^k*x+C :=
  tail.book ▸ (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hs))

private theorem lowerSize (t : Nat) : 9*seed t<8*X t := by
  have hist := (pivotHistory t).2.2.2.2.book
  have big := (pivotHistory t).1
  simp only [Nat.reducePow] at hist
  omega

private theorem addInside {t i y S C : Nat} (prior : ∀ j<i, Inside t (orbit (X t) j))
    (current : Inside t y) (book : Segment (X t) y i S C) :
    ∀ j<i+1, Inside t (orbit (X t) j) := by
  intro j hj
  by_cases earlier : j<i
  · exact prior j earlier
  have equal : j=i := by omega
  rw [equal,A2Header.physical_endpoint book.physical]
  exact current

private theorem firstUpper {t y k S C : Nat} (tail : Segment (X t) y k S C)
    (positive : 0<k) (upper : 2*seed t≤y) (width : y<3*seed t)
    (shape : Shape y k S C) (prior : ∀ i<k, Inside t (orbit (X t) i)) :
    FirstUpper t :=
  ⟨y,k,S,C,upper,width,(bits tail positive).2,shape,prior,
    tail,compose (pivotHistory t).2.2.2.2 tail⟩

private theorem lower {t y k S C : Nat} (tail : Segment (X t) y k S C)
    (positive : 0<k) (length : k≤5) (smaller : y<X t) :
    Lower t := by
  obtain ⟨big,_,cap,_,history⟩ := pivotHistory t
  have inner := bits tail positive
  have full := compose history tail
  exact ⟨y,k,S,C,positive,length,smaller,(B8ExactBalance.covers_iff tail).2 smaller,
    tail,full,consumeUnderThree (by omega) smaller (by omega) inner.1 inner.2 full⟩

private theorem partition_after121 {t W : Nat} (toW : Segment (X t) W 3 4 23)
    (prior4 : ∀ i<4, Inside t (orbit (X t) i)) : Lower t ∨ FirstUpper t := by
  obtain ⟨big,_,cap,_,_⟩ := pivotHistory t
  have floor := lowerSize t
  obtain ⟨f,fPos,fEdge⟩ := next (bits toW (by decide)).1 (bits toW (by decide)).2
  by_cases oneF : f=1
  · rw [oneF] at fEdge
    have full : Segment (X t) (step W) 4 5 85 := attach toW fEdge
    have book : 32*step W=81*X t+85 := full.book
    have sh : Shape (step W) 4 5 85 := Or.inr (Or.inl ⟨rfl,rfl,rfl,by omega⟩)
    exact Or.inr (firstUpper full (by decide) (by omega) (by omega) sh prior4)
  by_cases strongF : 3≤f
  · have full := attach toW fEdge
    have bound := scale full (show 7≤4+f by omega)
    change 128*step W≤81*X t+85 at bound
    exact Or.inl (lower full (by decide) (by decide) (by omega))
  have twoF : f=2 := by omega
  rw [twoF] at fEdge
  have toB : Segment (X t) (step W) 4 6 85 := attach toW fEdge
  have eqB : 64*step W=81*X t+85 := toB.book
  have Bband : Inside t (step W) := ⟨by omega,by omega⟩
  have prior5 := addInside prior4 Bband toB
  obtain ⟨g,gPos,gEdge⟩ := next (step_pos W) (step_odd W)
  by_cases bigG : 2≤g
  · have full := attach toB gEdge
    have bound := scale full (show 8≤6+g by omega)
    change 256*step (step W)≤243*X t+319 at bound
    exact Or.inl (lower full (by decide) (by decide) (by omega))
  have oneG : g=1 := by omega
  rw [oneG] at gEdge
  have full : Segment (X t) (step (step W)) 5 7 319 := attach toB gEdge
  have book : 128*step (step W)=243*X t+319 := full.book
  have sh : Shape (step (step W)) 5 7 319 := Or.inr (Or.inr ⟨rfl,rfl,rfl,by omega⟩)
  exact Or.inr (firstUpper full (by decide) (by omega) (by omega) sh prior5)

private theorem partition_after12 {t A : Nat} (a2 : Segment (X t) A 2 3 5)
    (prior3 : ∀ i<3, Inside t (orbit (X t) i)) : Lower t ∨ FirstUpper t := by
  obtain ⟨big,_,cap,_,_⟩ := pivotHistory t
  have floor := lowerSize t
  obtain ⟨e,ePos,eEdge⟩ := next (bits a2 (by decide)).1 (bits a2 (by decide)).2
  by_cases bigE : 2≤e
  · have full := attach a2 eEdge
    have bound := scale full (show 5≤3+e by omega)
    change 32*step A≤27*X t+23 at bound
    exact Or.inl (lower full (by decide) (by decide) (by omega))
  have oneE : e=1 := by omega
  rw [oneE] at eEdge
  let W := step A
  have toW : Segment (X t) W 3 4 23 := attach a2 eEdge
  have eqW : 16*W=27*X t+23 := toW.book
  have Wband : Inside t W := ⟨by omega,by omega⟩
  have prior4 := addInside prior3 Wband toW
  exact partition_after121 toW prior4

private theorem partition_after1 {t J : Nat} (one : Segment (X t) J 1 1 1)
    (prior2 : ∀ i<2, Inside t (orbit (X t) i)) : Lower t ∨ FirstUpper t := by
  obtain ⟨big,_,cap,_,_⟩ := pivotHistory t
  have floor := lowerSize t
  obtain ⟨a,aPos,aEdge⟩ := next (bits one (by decide)).1 (bits one (by decide)).2
  by_cases oneA : a=1
  · rw [oneA] at aEdge
    have pair : Segment (X t) (step J) 2 2 5 := attach one aEdge
    have book : 4*step J=9*X t+5 := pair.book
    have sh : Shape (step J) 2 2 5 := Or.inl ⟨rfl,rfl,rfl,by omega⟩
    exact Or.inr (firstUpper pair (by decide) (by omega) (by omega) sh prior2)
  by_cases strongA : 3≤a
  · have full := attach one aEdge
    have bound := scale full (show 4≤1+a by omega)
    change 16*step J≤9*X t+5 at bound
    exact Or.inl (lower full (by decide) (by decide) (by omega))
  have twoA : a=2 := by omega
  rw [twoA] at aEdge
  have a2 : Segment (X t) (step J) 2 3 5 := attach one aEdge
  have eqA : 8*step J=9*X t+5 := a2.book
  have Aband : Inside t (step J) := ⟨by omega,by omega⟩
  have prior3 := addInside prior2 Aband a2
  exact partition_after12 a2 prior3

/-- Within five physical returns every seed either repays the exact
balance below X or reaches its first upper frontier at 2N. -/
theorem first_partition (t : Nat) : Lower t ∨ FirstUpper t := by
  obtain ⟨big,nx,cap,phase,_⟩ := pivotHistory t
  have floor := lowerSize t
  let J := (3*X t+1)/2
  have eqJ : 2*J=3*X t+1 := by dsimp only [J]; omega
  have one : Segment (X t) J 1 1 1 := compile_word [1] (by omega) (by omega)
    (by omega) (by dsimp only [J]; omega) (by simp [ValWord]) eqJ
  have Jband : Inside t J := ⟨by omega,by omega⟩
  have prior1 : ∀ i<1, Inside t (orbit (X t) i) := by
    intro i hi
    have iz : i=0 := by omega
    subst i
    change Inside t (X t)
    exact ⟨Nat.le_refl _,by omega⟩
  have prior2 := addInside prior1 Jband one
  exact partition_after1 one prior2

theorem activation_frontier (t : Nat) : Paid (seed t) ∨ Lower t ∨ FirstUpper t := by
  rcases Front4bQ81C7Next.actualPivot t with paid|_
  · exact Or.inl paid
  · exact Or.inr (first_partition t)

end CollatzCharacterBridge.Q81FirstFrontier
