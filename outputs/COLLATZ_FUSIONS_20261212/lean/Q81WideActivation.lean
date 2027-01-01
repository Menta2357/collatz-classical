import Q81HighConsumers
import Q81PhaseThreeInjective

namespace CollatzCharacterBridge.Q81WideActivation

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory)
open Q81PhaseThreeInjective (AllowedThree LimitedEdge Follows q81_prefix_injective)
open Q81ProtectedActivation (Lower)
open Q81HighConsumers (physical_next pay_quarter)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

def Inside (t y : Nat) : Prop := X t≤y ∧ y<6*seed t

private abbrev cut (t k : Nat) : Nat := orbit (X t) k

/-- All cuts strictly before the final edge are in the wider band.
The two remaining exits retain their actual clocks and exact costs. -/
def OpenEvent (t limit : Nat) : Prop :=
  ∃ k S C a, k+1≤limit ∧ (∀ i≤k, Inside t (cut t i)) ∧ Follows LimitedEdge (X t) k ∧
    ((a=1 ∧ 6*seed t≤cut t (k+1) ∧ cut t (k+1)<9*seed t) ∨
      (a=3 ∧ 4*seed t≤cut t k ∧ cut t k%9=8)) ∧
    Segment (X t) (cut t k) k S C ∧ Segment (cut t k) (cut t (k+1)) 1 a 1 ∧
    Segment (seed t) (cut t (k+1)) (67+k+1) (106+S+a)
      (3*(3^k*B67+2^106*C)+2^(106+S))

def capacity (t : Nat) : Nat := (6*seed t-X t+1)/2

private theorem next (t k : Nat) : ∃ a, 1≤a ∧ Segment (cut t k) (cut t (k+1)) 1 a 1 := by
  obtain ⟨_,above,_,phase,_⟩ := pivotHistory t
  exact physical_next _ (orbit_pos _ (by omega) _) (orbit_odd _ (by omega : X t%2=1) _)

theorem localBook (t k : Nat) : ∃ S C, Segment (X t) (cut t k) k S C := by
  induction k with
  | zero => exact ⟨0,0,⟨A2Header.Physical.refl _,by simp [orbit]⟩⟩
  | succ k ih =>
    obtain ⟨_,_,pre⟩ := ih
    obtain ⟨_,_,edge⟩ := next t k
    exact ⟨_,_,compose pre edge⟩

private theorem makeLower {t k S C a limit : Nat} (pre : Segment (X t) (cut t k) k S C)
    (last : Segment (cut t k) (cut t (k+1)) 1 a 1) (time : k+1≤limit)
    (smaller : cut t (k+1)<X t) : Lower t limit := by
  obtain ⟨large,_,cap,_,history⟩ := pivotHistory t
  have tail : Segment (X t) (cut t (k+1)) (k+1) (S+a) (3*C+2^S) := by
    simpa only [Nat.pow_one,Nat.mul_one] using compose pre last
  have whole := compose history tail
  exact ⟨_,_,_,_,by omega,time,smaller,(B8ExactBalance.covers_iff tail).2 smaller,tail,whole,
    Front4bB8Weak.consumeUnderThree (by omega) smaller (by omega) (step_pos _) (step_odd _) whole⟩

private theorem makeOpen {t k S C a limit : Nat} (pre : Segment (X t) (cut t k) k S C)
    (last : Segment (cut t k) (cut t (k+1)) 1 a 1) (time : k+1≤limit)
    (inBand : ∀ i≤k, Inside t (cut t i)) (track : Follows LimitedEdge (X t) k)
    (failure : (a=1 ∧ 6*seed t≤cut t (k+1) ∧ cut t (k+1)<9*seed t) ∨
      (a=3 ∧ 4*seed t≤cut t k ∧ cut t k%9=8)) : OpenEvent t limit := by
  refine ⟨k,S,C,a,time,inBand,track,failure,pre,last,?_⟩
  simpa only [Nat.pow_one,Nat.mul_one] using compose (compose (pivotHistory t).2.2.2.2 pre) last

/-- Deleting the slot of the last index preserves the earlier distinct slots. -/
private theorem impossibleFit (n : Nat) (f : Nat→Nat) (fit : ∀ i≤n, f i<n)
    (unique : ∀ i≤n, ∀ j≤n, f i=f j → i=j) : False := by
  induction n generalizing f with
  | zero => have no := fit 0 (by decide); omega
  | succ n ih =>
    let g (i : Nat) := if f i<f (n+1) then f i else f i-1
    have avoid (i : Nat) (hi : i≤n) : f i≠f (n+1) := by
      intro eq
      have impossible := unique i (by omega) (n+1) (by omega) eq
      omega
    apply ih g
    · intro i hi
      have h := fit i (by omega)
      have lastFit := fit (n+1) (by omega)
      have ne := avoid i hi
      dsimp only [g]
      split <;> omega
    · intro i hi j hj eq
      have neI := avoid i hi
      have neJ := avoid j hj
      dsimp only [g] at eq
      have same : f i=f j := by split at eq <;> split at eq <;> omega
      exact unique i (by omega) j (by omega) same

private theorem firstFailure (good : Nat→Prop) (n : Nat) (bad : ¬ ∀ i≤n, good i) :
    ∃ k≤n, ¬good k ∧ ∀ j<k, good j := by
  induction n with
  | zero =>
    refine ⟨0,by omega,?_,fun j h => by omega⟩
    intro all
    exact bad (fun i hi => by rw [show i=0 by omega]; exact all)
  | succ n ih =>
    by_cases earlier : ∀ i≤n, good i
    · refine ⟨n+1,by omega,?_,fun j hj => earlier j (by omega)⟩
      intro last
      apply bad
      intro i hi
      by_cases old : i≤n
      · exact earlier i old
      · rw [show i=n+1 by omega]
        exact last
    · obtain ⟨k,hi,fail,track⟩ := ih earlier
      exact ⟨k,by omega,fail,track⟩

private theorem boundary {t k S C a limit : Nat} (pre : Segment (X t) (cut t k) k S C)
    (last : Segment (cut t k) (cut t (k+1)) 1 a 1) (time : k+1≤limit)
    (inBand : ∀ i≤k, Inside t (cut t i)) (track : Follows LimitedEdge (X t) k)
    (live : 1≤a) (edge : LimitedEdge (cut t k) (cut t (k+1)))
    (outside : ¬Inside t (cut t (k+1))) : Lower t limit ∨ OpenEvent t limit := by
  by_cases below : cut t (k+1)<X t
  · exact Or.inl (makeLower pre last time below)
  obtain ⟨lower,width⟩ := inBand k (by omega)
  have book := last.book
  have upper : 6*seed t≤cut t (k+1) := by
    by_cases hi : cut t (k+1)<6*seed t
    · exact False.elim (outside ⟨by omega,hi⟩)
    · omega
  have one : a=1 := by
    rcases edge with edge|edge|⟨_,edge⟩
    · by_cases larger : 2≤a
      · have compare := Nat.mul_le_mul_right (cut t (k+1))
          (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) larger)
        change 4*cut t (k+1)≤2^a*cut t (k+1) at compare
        rw [book] at compare
        have pos : 0<cut t (k+1) := step_pos _
        omega
      · omega
    · omega
    · omega
  rw [one] at last
  have bound : 2*cut t (k+1)=3*cut t k+1 := last.book
  exact Or.inr (makeOpen pre last time inBand track (Or.inl ⟨rfl,upper,by omega⟩))

private theorem phaseEight {N p z : Nat} (large : 32≤N) (predecessor : p<6*N)
    (height : 4*N≤z) (nonzero : p%3≠0) (edge : LimitedEdge p z)
    (bad : ¬AllowedThree z) : z%9=8 := by
  have notOne : z%3≠1 := fun h => bad (Or.inl h)
  have notTwo : z%9≠2 := fun h => bad (Or.inr h)
  rcases edge with edge|edge|⟨_,edge⟩ <;> omega

private theorem forbidden {t k limit : Nat} (time : k+1≤limit)
    (inBand : ∀ i≤k, Inside t (cut t i)) (track : Follows LimitedEdge (X t) k)
    (bad : ¬ LimitedEdge (cut t k) (cut t (k+1))) : A2FirstCrossingFusion.Paid (seed t) ∨
      Lower t limit ∨ OpenEvent t limit := by
  obtain ⟨S,C,pre⟩ := localBook t k
  obtain ⟨a,live,last⟩ := next t k
  obtain ⟨big,_,xCap,_,history⟩ := pivotHistory t
  obtain ⟨lowY,capY⟩ := inBand k (by omega)
  have b : 2^a*cut t (k+1)=3*cut t k+1 := last.book
  have strong : 3≤a := by
    by_cases one : a=1
    · rw [one] at b
      exact False.elim (bad (Or.inl b))
    by_cases two : a=2
    · rw [two] at b
      exact False.elim (bad (Or.inr (Or.inl b)))
    omega
  by_cases narrow : cut t k<4*seed t+1
  · exact Or.inl (Or.inr (pay_quarter (compose history pre) last strong narrow))
  by_cases larger : 4≤a
  · have pow := Nat.mul_le_mul_right (cut t (k+1))
      (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) larger)
    change 16*cut t (k+1)≤2^a*cut t (k+1) at pow
    rw [b] at pow
    have pivot := history.book
    simp only [Nat.reducePow] at pivot
    exact Or.inr (Or.inl (makeLower pre last time (by omega)))
  have a3 : a=3 := by omega
  rw [a3] at last b
  have forbiddenPhase : ¬AllowedThree (cut t k) := fun h => bad (Or.inr (Or.inr ⟨h,b⟩))
  have kPos : 0<k := by
    by_cases e : k=0
    · subst k
      change ¬X t<4*seed t+1 at narrow
      omega
    · omega
  have prev := track (k-1) (by omega)
  rw [show k-1+1=k by omega] at prev
  have preWidth : cut t (k-1)<6*seed t := (inBand (k-1) (by omega)).2
  have preNonzero : cut t (k-1)%3≠0 := by
    by_cases zero : k-1=0
    · rw [zero]
      change X t%3≠0
      rw [Front4bQ81C7Next.xAffine t]
      omega
    · have before := track (k-1-1) (by omega)
      have mod3 := Q81PhaseThreeInjective.target_not_multiple_three before
      rw [show k-1-1+1=k-1 by omega] at mod3
      exact mod3
  have phase : cut t k%9=8 :=
    phaseEight (by omega) preWidth (by omega) preNonzero prev forbiddenPhase
  exact Or.inr (Or.inr (makeOpen pre last time inBand track (Or.inr ⟨rfl,by omega,phase⟩)))

/-- Finiteness of the wider protected band, with all phase-safe threes
admitted to the no-repetition argument. -/
theorem wide_activation (t : Nat) :
    A2FirstCrossingFusion.Paid (seed t) ∨ Lower t (capacity t+1) ∨ OpenEvent t (capacity t+1) := by
  let good (i : Nat) := Inside t (cut t i) ∧ LimitedEdge (cut t i) (cut t (i+1))
  have anchorOdd : X t%2=1 := by have p := (pivotHistory t).2.2.2.1; omega
  have fail : ¬∀ i≤capacity t, good i := by
    intro all
    have track : Follows LimitedEdge (X t) (capacity t) := fun i hi => (all i (by omega)).2
    let slot (i : Nat) := (cut t i-X t)/2
    have fit : ∀ i≤capacity t, slot i<capacity t := by
      intro i hi
      obtain ⟨l,r⟩ := (all i hi).1
      have odd := orbit_odd (X t) anchorOdd i
      dsimp only [slot,capacity]
      omega
    have inj : ∀ i≤capacity t, ∀ j≤capacity t, slot i=slot j → i=j := by
      intro i hi j hj eq
      have li := (all i hi).1.1
      have lj := (all j hj).1.1
      have oi := orbit_odd (X t) anchorOdd i
      have oj := orbit_odd (X t) anchorOdd j
      dsimp only [slot,cut] at eq li lj
      exact q81_prefix_injective t _ track i hi j hj (by omega)
    exact impossibleFit _ _ fit inj
  obtain ⟨k,hk,bad,prior⟩ := firstFailure good (capacity t) fail
  by_cases still : Inside t (cut t k)
  · have inBand : ∀ i≤k, Inside t (cut t i) := by
      intro i hi
      by_cases lt : i<k
      · exact (prior i lt).1
      · rw [show i=k by omega]; exact still
    exact forbidden (by omega) inBand (fun i hi => (prior i hi).2) (fun h => bad ⟨still,h⟩)
  have pos : 0<k := by
    by_cases zero : k=0
    · subst k
      have cap := (pivotHistory t).2.2.1
      change ¬(X t≤X t ∧ X t<6*seed t) at still
      omega
    · omega
  let j := k-1
  have eq : j+1=k := by dsimp only [j]; omega
  rw [←eq] at still
  obtain ⟨S,C,pre⟩ := localBook t j
  obtain ⟨a,live,last⟩ := next t j
  exact Or.inr (boundary pre last (by omega) (fun i hi => (prior i (by omega)).1)
    (fun i hi => (prior i (by omega)).2) live (prior j (by omega)).2 still)

end CollatzCharacterBridge.Q81WideActivation
