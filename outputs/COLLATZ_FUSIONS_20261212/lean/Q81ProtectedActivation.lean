import B8ExactBalance
import Q81NoLowCycle

namespace CollatzCharacterBridge.Q81ProtectedActivation

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory)
open Q81NoLowCycle (LowEdge LowPath tailInjective)
open A2FirstCrossingFusion (Paid)
open Front4bB8Weak (Outcome consumeUnderThree)

set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

def Inside (t y : Nat) : Prop := X t≤y ∧ y<4*seed t

def Lower (t limit : Nat) : Prop :=
  ∃ y k S C, 0<k ∧ k≤limit ∧ y<X t ∧ B8ExactBalance.covers (X t) k S C ∧
    Segment (X t) y k S C ∧
    Segment (seed t) y (67+k) (106+S) (3^k*B67+2^106*C) ∧ Outcome (seed t) (X t)

/-- The first unprotected height is attained by a real valuation one.
The source point and the endpoint retain their local and absolute history. -/
def Escape (t limit : Nat) : Prop :=
  ∃ k S C, k+1≤limit ∧
    (∀ i≤k, Inside t (orbit (X t) i)) ∧ LowPath (X t) (k+1) ∧
    4*seed t≤orbit (X t) (k+1) ∧ orbit (X t) (k+1)<6*seed t ∧
    Segment (X t) (orbit (X t) k) k S C ∧
    Segment (orbit (X t) k) (orbit (X t) (k+1)) 1 1 1 ∧
    Segment (seed t) (orbit (X t) (k+1)) (67+k+1) (106+S+1)
      (3*(3^k*B67+2^106*C)+2^(106+S))

def capacity (t : Nat) : Nat := (4*seed t-X t+1)/2

private theorem next (t k : Nat) : ∃ a, 1≤a ∧
    Segment (orbit (X t) k) (orbit (X t) (k+1)) 1 a 1 := by
  have xPos : 0<X t := by have h := pivotHistory t; omega
  have xOdd : X t%2=1 := by have h := (pivotHistory t).2.2.2.1; omega
  let y := orbit (X t) k
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor y (orbit_odd _ xOdd _)
  exact ⟨a,live,P5R3S5.step_segment y a (orbit_pos _ xPos _) (orbit_odd _ xOdd _) live factor⟩

private theorem book (t k : Nat) :
    ∃ S C, Segment (X t) (orbit (X t) k) k S C := by
  induction k with
  | zero => exact ⟨0,0,⟨A2Header.Physical.refl _,by simp [orbit]⟩⟩
  | succ k ih =>
    obtain ⟨S,C,pre⟩ := ih
    obtain ⟨a,_,last⟩ := next t k
    exact ⟨_,_,compose pre last⟩

private theorem stage (t m : Nat) :
    Paid (seed t) ∨ Lower t m ∨ Escape t m ∨
      ((∀ i≤m, Inside t (orbit (X t) i)) ∧ LowPath (X t) m) := by
  induction m with
  | zero =>
    have cap := (pivotHistory t).2.2.1
    refine Or.inr (Or.inr (Or.inr ⟨?_,?_⟩))
    · intro i hi
      have iz : i=0 := by omega
      subst i
      change X t≤X t ∧ X t<4*seed t
      omega
    · intro i hi
      omega
  | succ m ih =>
    rcases ih with paid|lower|escape|⟨inside,low⟩
    · exact Or.inl paid
    · obtain ⟨y,k,S,C,live,bnd,tail⟩ := lower
      exact Or.inr (Or.inl ⟨y,k,S,C,live,by omega,tail⟩)
    · obtain ⟨k,S,C,bnd,tail⟩ := escape
      exact Or.inr (Or.inr (Or.inl ⟨k,S,C,by omega,tail⟩))
    obtain ⟨S,C,pre⟩ := book t m
    obtain ⟨a,live,edge⟩ := next t m
    obtain ⟨large,_,cap,_,origin⟩ := pivotHistory t
    let y := orbit (X t) m
    let z := orbit (X t) (m+1)
    have yInside : X t≤y ∧ y<4*seed t := inside m (by omega)
    have edgeEq : 2^a*z=3*y+1 := edge.book
    have old := compose origin pre
    have zp : 0<z := step_pos y
    have zo : z%2=1 := step_odd y
    by_cases strong : 3≤a
    · obtain ⟨wp,wo,wn,main,source,_⟩ := A2SecondOne.quarter_capture old
        (by omega : y<4*seed t+1) strong edgeEq.symm
      exact Or.inl (Or.inr ⟨_,_,_,_,_,_,_,_,wp,wo,wn,zp,zo,main,source⟩)
    have lowEdge : LowEdge y z := by
      have options : a=1 ∨ a=2 := by omega
      rcases options with one|two
      · exact Or.inl (by rw [one] at edgeEq; exact edgeEq)
      · exact Or.inr (by rw [two] at edgeEq; exact edgeEq)
    have nextLow : LowPath (X t) (m+1) := by
      intro i hi
      by_cases earlier : i<m
      · exact low i earlier
      have e : i=m := by omega
      rw [e]
      exact lowEdge
    by_cases below : z<X t
    · have tail : Segment (X t) z (m+1) (S+a) (3*C+2^S) := by
        simpa only [Nat.pow_one,Nat.mul_one] using compose pre edge
      have full := compose origin tail
      exact Or.inr (Or.inl ⟨z,m+1,S+a,3*C+2^S,by omega,by omega,below,
        (B8ExactBalance.covers_iff tail).2 below,tail,full,
        consumeUnderThree (by omega) below (by omega) zp zo full⟩)
    by_cases upper : 4*seed t≤z
    · have one : a=1 := by
        by_cases e : a=2
        · rw [e] at edgeEq
          change 4*z=3*y+1 at edgeEq
          omega
        · omega
      rw [one] at edge
      have upperEq : 2*z=3*y+1 := edge.book
      have full : Segment (seed t) z (67+m+1) (106+S+1)
          (3*(3^m*B67+2^106*C)+2^(106+S)) := by
        simpa only [Nat.pow_one,Nat.mul_one] using compose old edge
      exact Or.inr (Or.inr (Or.inl ⟨m,S,C,by omega,inside,nextLow,upper,by omega,pre,edge,full⟩))
    refine Or.inr (Or.inr (Or.inr ⟨?_,nextLow⟩))
    intro i hi
    by_cases earlier : i≤m
    · exact inside i earlier
    have equal : i=m+1 := by omega
    rw [equal]
    exact ⟨by omega,by omega⟩

/-- An injective finite list of n+1 positions cannot occupy n slots. -/
private theorem collision (n : Nat) (f : Nat→Nat) (fit : ∀ i≤n, f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  induction n generalizing f with
  | zero => have no := fit 0 (by decide); omega
  | succ n ih =>
    by_cases repetition : ∃ j, 1≤j ∧ j≤n+1 ∧ f 0=f j
    · obtain ⟨j,hj,bnd,e⟩ := repetition
      exact ⟨0,j,by omega,bnd,e⟩
    let g (i : Nat) := if f (i+1)<f 0 then f (i+1) else f (i+1)-1
    have exclude (i : Nat) (hi : i≤n) : f (i+1)≠f 0 := by
      intro eq
      exact repetition ⟨i+1,by omega,by omega,eq.symm⟩
    have place (i : Nat) (hi : i≤n) : g i<n := by
      have a := fit (i+1) (by omega)
      have b := fit 0 (by omega)
      have ne := exclude i hi
      dsimp only [g]
      split <;> omega
    obtain ⟨i,j,lt,bnd,e⟩ := ih g place
    have ei := exclude i (by omega)
    have ej := exclude j bnd
    dsimp only [g] at e
    split at e <;> split at e <;> exact ⟨i+1,j+1,by omega,by omega,by omega⟩

/-- Total within the protected band, with a bound depending only on the
original seed and pivot. The high alternative is the actual first exit. -/
theorem protected_activation (t : Nat) :
    Paid (seed t) ∨ Lower t (capacity t) ∨ Escape t (capacity t) := by
  rcases stage t (capacity t) with paid|lower|escape|⟨inside,low⟩
  · exact Or.inl paid
  · exact Or.inr (Or.inl lower)
  · exact Or.inr (Or.inr escape)
  have anchorOdd : X t%2=1 := by have h := (pivotHistory t).2.2.2.1; omega
  let slot (i : Nat) := (orbit (X t) i-X t)/2
  have placed : ∀ i≤capacity t, slot i<capacity t := by
    intro i hi
    obtain ⟨left,right⟩ := inside i hi
    have odd := orbit_odd (X t) anchorOdd i
    dsimp only [slot,capacity]
    omega
  obtain ⟨i,j,lt,bnd,matchSlot⟩ := collision (capacity t) slot placed
  have oi := orbit_odd (X t) anchorOdd i
  have oj := orbit_odd (X t) anchorOdd j
  have li := (inside i (by omega)).1
  have lj := (inside j bnd).1
  dsimp only [slot] at matchSlot
  have matchOrbit : orbit (X t) i=orbit (X t) j := by omega
  have same := tailInjective t (capacity t) low i (by omega) j bnd matchOrbit
  omega

/-- The remaining first high cut and its next physical *low* edge.
The two histories remain connected without restarting the seed. -/
def WeakEscape (t limit : Nat) : Prop :=
  ∃ k S C a, k+1≤limit ∧ (∀ i≤k, Inside t (orbit (X t) i)) ∧
    4*seed t≤orbit (X t) (k+1) ∧ orbit (X t) (k+1)<6*seed t ∧
    1≤a ∧ a≤3 ∧
    Segment (X t) (orbit (X t) (k+1)) (k+1) S C ∧
    Segment (orbit (X t) (k+1)) (orbit (X t) (k+2)) 1 a 1 ∧
    Segment (seed t) (orbit (X t) (k+2)) (67+k+2) (106+S+a)
      (3*(3^(k+1)*B67+2^106*C)+2^(106+S))

/-- The edge after the first escape is consumed as well whenever it
has valuation at least four. -/
theorem handle_escape {t limit : Nat} (esc : Escape t limit) :
    Lower t (limit+1) ∨ WeakEscape t limit := by
  obtain ⟨k,S,C,steps,inside,_,high,width,pre,out,_⟩ := esc
  obtain ⟨a,live,entry⟩ := next t (k+1)
  have tail : Segment (X t) (orbit (X t) (k+1)) (k+1) (S+1) (3*C+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose pre out
  let z := orbit (X t) (k+2)
  have edge : 2^a*z=3*orbit (X t) (k+1)+1 := entry.book
  obtain ⟨big,_,cap,_,origin⟩ := pivotHistory t
  have above : 18*seed t+1<16*X t := by
    have facts := origin.book
    simp only [Nat.reducePow] at facts
    omega
  by_cases strong : 4≤a
  · have pow : 16≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong
    have bound := Nat.mul_le_mul_right z pow
    rw [edge] at bound
    have below : z<X t := by omega
    have fullTail := compose tail entry
    have history := compose origin fullTail
    have liveZ : 0<z := step_pos _
    have oddZ : z%2=1 := step_odd _
    exact Or.inl ⟨z,k+2,_,_,by omega,by omega,below,
      (B8ExactBalance.covers_iff fullTail).2 below,fullTail,history,
      consumeUnderThree (by omega) below (by omega) liveZ oddZ history⟩
  have absolute := compose (compose origin tail) entry
  have result : Segment (seed t) z (67+k+2) (106+(S+1)+a)
      (3*(3^(k+1)*B67+2^106*(3*C+2^S))+2^(106+(S+1))) := by
    simpa only [Nat.pow_one,Nat.mul_one,Nat.add_assoc] using absolute
  exact Or.inr ⟨k,S+1,3*C+2^S,a,steps,inside,high,width,live,by omega,tail,entry,result⟩

theorem protected_activation_next (t : Nat) :
    Paid (seed t) ∨ Lower t (capacity t+1) ∨ WeakEscape t (capacity t) := by
  rcases protected_activation t with paid|lower|escape
  · exact Or.inl paid
  · obtain ⟨y,k,S,C,live,bnd,tail⟩ := lower
    exact Or.inr (Or.inl ⟨y,k,S,C,live,by omega,tail⟩)
  · exact Or.inr (handle_escape escape)

/-- The remaining high alternative occurs for an infinite weak class.
Its first four physical valuations are one and the fifth is two. -/
theorem weak_escape_family {t : Nat} (residue : t%32=26) :
    Escape t 4 ∧ ∃ p, Segment (orbit (X t) 4) p 1 2 1 := by
  obtain ⟨large,nx,cap,phase,origin⟩ := pivotHistory t
  have xPos : 0<X t := by omega
  have xOdd : X t%2=1 := by omega
  have dyadic : X t%128=31 := by rw [Front4bQ81C7Next.xAffine t]; omega
  let q := (X t+1)/32
  have qe : 2^(4+1)*q-1=X t := by dsimp only [q]; omega
  have qp : 0<q := by dsimp only [q]; omega
  have qm : q%4=1 := by dsimp only [q]; omega
  obtain ⟨endpoint,ones⟩ := FixedSourceRun.ones_prefix 4 q qp
  rw [qe] at endpoint ones
  have short (i : Nat) (hi : i≤4) :
      Segment (X t) (orbit (X t) i) i i (3^i-2^i) :=
    A2HalfAdaptive.ones_segment (X t) i xPos xOdd (fun j hj => ones j (by omega))
  have before : ∀ i≤3, Inside t (orbit (X t) i) := by
    intro i hi
    have book := (short i (by omega)).book
    change X t≤orbit (X t) i ∧ orbit (X t) i<4*seed t
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases cases with h|h|h|h <;> subst i <;>
      simp only [Nat.reducePow,Nat.reduceSub,Nat.mul_one,Nat.one_mul] at book <;> omega
  have low : LowPath (X t) (3+1) := fun i hi => Or.inl (ones i hi).symm
  have last : Segment (orbit (X t) 3) (orbit (X t) 4) 1 1 1 :=
    P5R3S5.step_segment _ 1 (orbit_pos _ xPos _) (orbit_odd _ xOdd _) (by decide)
      (ones 3 (by decide))
  have abs : Segment (seed t) (orbit (X t) 4) (67+3+1) (106+3+1)
      (3*(3^3*B67+2^106*19)+2^(106+3)) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose (compose origin (short 3 (by decide))) last
  have book4 : 16*orbit (X t) 4=81*X t+65 := (short 4 (by decide)).book
  have hi : 4*seed t≤orbit (X t) 4 := by omega
  have width : orbit (X t) 4<6*seed t := by omega
  let p := (243*q-1)/2
  have book5 : 4*p=3*orbit (X t) 4+1 := by
    rw [endpoint]
    dsimp only [p]
    omega
  have pPos : 0<p := by dsimp only [p]; omega
  have pOdd : p%2=1 := by dsimp only [p]; omega
  exact ⟨⟨3,3,19,by decide,before,low,hi,width,short 3 (by decide),last,abs⟩,
    p,A2SecondSwitchWordCompiler.compile_word [2] (orbit_pos _ xPos _) (orbit_odd _ xOdd _)
      pPos pOdd (by simp [A2SecondSwitchWordCompiler.ValWord]) book5⟩

end CollatzCharacterBridge.Q81ProtectedActivation
