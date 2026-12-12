import Q81HardMacroGraph
import Q81HighThreeCapture
import Q81WideActivation

namespace CollatzCharacterBridge.Q81HardOrbit

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X pivotHistory)
open Front4bRowC7 (seed)
open Q81PhaseThreeInjective (AllowedThree LimitedEdge)
open Q81HardMacroGraph (SmallEdge HardEdge)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open A2FirstCrossingFusion (Paid)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

abbrev cut (t i : Nat) : Nat := orbit (X t) i
def Banded (t : Nat) : Prop := ∀ i, X t≤cut t i ∧ cut t i<6*seed t

theorem cut_positive (t i : Nat) : 0<cut t i := by
  have above := (pivotHistory t).2.1
  exact orbit_pos _ (by omega) _

theorem cut_odd (t i : Nat) : cut t i%2=1 := by
  have phase := (pivotHistory t).2.2.2.1
  exact orbit_odd _ (by omega : X t%2=1) _

theorem pivot_large (t : Nat) : 18*seed t+1<16*X t := by
  obtain ⟨large,_,_,_,history⟩ := pivotHistory t
  have pivot := history.book
  simp only [Nat.reducePow] at pivot
  omega

theorem raw_edge (t i : Nat) : ∃ a, 1≤a ∧ Segment (cut t i) (cut t (i+1)) 1 a 1 :=
  Q81HighConsumers.physical_next _ (cut_positive t i) (cut_odd t i)

theorem small_along {t : Nat} (band : Banded t) (i : Nat) :
    SmallEdge (cut t i) (cut t (i+1)) := by
  obtain ⟨a,live,path⟩ := raw_edge t i
  have book := path.book
  have hi := (band i).2
  have lo := (band (i+1)).1
  have pivot := pivot_large t
  have short : a≤3 := by
    by_cases large : 4≤a
    · have fence := Nat.mul_le_mul_right (cut t (i+1))
        (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) large)
      change 16*cut t (i+1)≤2^a*cut t (i+1) at fence
      rw [book] at fence
      omega
    · omega
  have cases : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases cases with eq|eq|eq
  · rw [eq] at book
    exact Or.inl book
  · rw [eq] at book
    exact Or.inr (Or.inl book)
  · rw [eq] at book
    exact Or.inr (Or.inr book)

private theorem target_nonzero {p q : Nat} (edge : SmallEdge p q) : q%3≠0 := by
  rcases edge with eq|eq|eq <;> omega

private theorem cut_nonzero {t : Nat} (band : Banded t) (i : Nat) : cut t i%3≠0 := by
  cases i with
  | zero =>
    change X t%3≠0
    rw [Front4bQ81C7Next.xAffine t]
    omega
  | succ i => exact target_nonzero (small_along band i)

private theorem start_width {t : Nat} (band : Banded t) (j : Nat) :
    cut t j<6*seed t := (band j).2

private theorem make_edge {t i a : Nat} (positive : 0<a)
    (book : 2^a*cut t (i+1)=3*cut t i+1) :
    Segment (cut t i) (cut t (i+1)) 1 a 1 := by
  exact ⟨A2Header.Physical.edge (cut_positive t i) (cut_odd t i)
    (cut_positive t (i+1)) (cut_odd t (i+1)) positive book.symm,book⟩

private theorem rawPhaseEight {N p z : Nat} (large : 32≤N) (cap : p<6*N)
    (height : 4*N≤z) (nonzero : p%3≠0) (edge : SmallEdge p z)
    (bad : ¬AllowedThree z) : z%9=8 := by
  have notOne : z%3≠1 := fun h => bad (Or.inl h)
  have notTwo : z%9≠2 := fun h => bad (Or.inr h)
  rcases edge with eq|eq|eq <;> omega

private theorem before8 {N y z : Nat} (large : 32≤N) (yCap : y<6*N)
    (height : 4*N≤z) (phase : z%9=8) (edge : SmallEdge y z) : 2*z=3*y+1 := by
  rcases edge with eq|eq|eq <;> omega

private theorem beforeOne {N u y z : Nat} (cap : u<6*N)
    (height : 4*N≤z) (phase : z%9=8) (one : 2*z=3*y+1) (edge : SmallEdge u y) :
    2*y=3*u+1 := by
  rcases edge with eq|eq|eq <;> omega

private theorem twoBefore {t k : Nat} (band : Banded t) (high : 4*seed t≤cut t k)
    (phase : cut t k%9=8) : ∃ i, i+2=k ∧ Segment (cut t i) (cut t k) 2 2 5 := by
  obtain ⟨big,above,cap,xp,_⟩ := pivotHistory t
  cases k with
  | zero => change 4*seed t≤X t at high; omega
  | succ j =>
    have prev := small_along band j
    have one : 2*cut t (j+1)=3*cut t j+1 := before8 (by omega) (start_width band j) high phase prev
    cases j with
    | zero =>
      change 2*cut t 1=3*X t+1 at one
      change 4*seed t≤cut t 1 at high
      omega
    | succ i =>
      change 2*cut t (i+2)=3*cut t (i+1)+1 at one
      change 4*seed t≤cut t (i+2) at high
      change cut t (i+2)%9=8 at phase
      have first : 2*cut t (i+1)=3*cut t i+1 :=
        beforeOne (start_width band i) high phase one (small_along band i)
      have book : 4*cut t (i+2)=9*cut t i+5 := by omega
      exact ⟨i,rfl,compile_word [1,1] (cut_positive _ _) (cut_odd _ _)
        (cut_positive _ _) (cut_odd _ _) (by simp [ValWord]) book⟩

/-- Without a paid meeting, even after earlier hard words, a forbidden
three in the band retrospectively completes a fresh (2,1,1,3) block. -/
theorem hard_end {t k : Nat} (band : Banded t) (unpaid : ¬Paid (seed t))
    (notAllowed : ¬AllowedThree (cut t k))
    (last : Segment (cut t k) (cut t (k+1)) 1 3 1) :
    ∃ j, j+4=k+1 ∧ HardEdge (seed t) (cut t j) (cut t (k+1)) := by
  have high : 4*seed t≤cut t k := by
    by_cases small : cut t k<4*seed t+1
    · obtain ⟨S,C,past⟩ := Q81WideActivation.localBook t k
      have orig := compose (pivotHistory t).2.2.2.2 past
      exact False.elim (unpaid (Or.inr (Q81HighConsumers.pay_quarter orig last (by decide) small)))
    · omega
  obtain ⟨large,above,cap,_,origin⟩ := pivotHistory t
  have kPos : 0<k := by
    by_cases e : k=0
    · subst k
      change 4*seed t≤X t at high
      omega
    · omega
  have before := small_along band (k-1)
  rw [show k-1+1=k by omega] at before
  have phase := rawPhaseEight (by omega : 32≤seed t) (start_width band (k-1)) high
    (cut_nonzero band (k-1)) before notAllowed
  obtain ⟨i,rfl,pair⟩ := twoBefore band high phase
  let V := cut t i
  have vh : 3*V<8*seed t := by
    have top := start_width band (i+2)
    have book : 4*cut t (i+2)=9*V+5 := pair.book
    omega
  obtain ⟨SV,CV,pastV⟩ := Q81WideActivation.localBook t i
  have histV := compose origin pastV
  by_cases small : V<2*seed t+1
  · exact False.elim (unpaid (Or.inr (Q81HighThreeCapture.two_ones_half histV pair last small).2.2.2.2.2))
  by_cases phaseV : V%3=2
  · have height : V<3*seed t+2 := by omega
    exact False.elim (unpaid (Or.inr
      (Q81HighThreeCapture.phaseTwoPaid (V:=V) histV pair last phaseV height).2.2.2.2.2))
  have ipos : 0<i := by
    by_cases zero : i=0
    · subst i; change ¬X t<2*seed t+1 at small; omega
    · omega
  let j := i-1
  have ji : j+1=i := by dsimp only [j]; omega
  have prev := small_along band j
  rw [ji] at prev
  obtain ⟨R,C,past⟩ := Q81WideActivation.localBook t j
  have hist := compose origin past
  rcases prev with one|two|three
  · have oneStep : Segment (cut t j) V 1 1 1 := compile_word [1]
      (cut_positive _ _) (cut_odd _ _) (cut_positive _ _) (cut_odd _ _) (by simp [ValWord]) one
    have triple : Segment (cut t j) (cut t (i+2)) 3 3 19 := compose oneStep pair
    exact False.elim (unpaid (Or.inr
      (Q81HighThreeCapture.three_ones hist triple last (start_width band (i+2))).2.2.2.2.2))
  · have dose : Segment (cut t j) V 1 2 1 := compile_word [2]
      (cut_positive _ _) (cut_odd _ _) (cut_positive _ _) (cut_odd _ _) (by simp [ValWord]) two
    have book : 8*cut t (i+2+1)=3*cut t (i+2)+1 := last.book
    have top := start_width band (i+2)
    have capQ : 4*cut t (i+2+1)<9*seed t := by omega
    exact ⟨j,by omega,V,cut t (i+2),start_width band j,cut_nonzero band j,
      Nat.le_of_not_gt small,capQ,dose,pair,last⟩
  · have actual : 8*V=3*cut t j+1 := three
    omega

/-- A raw endpoint either uses the previous permitted grammar or
completes a hard macro of length four. -/
theorem raw_parse {t : Nat} (band : Banded t) (unpaid : ¬Paid (seed t)) (k : Nat) :
    LimitedEdge (cut t k) (cut t (k+1)) ∨
      ∃ j, j+4=k+1 ∧ HardEdge (seed t) (cut t j) (cut t (k+1)) := by
  rcases small_along band k with one|two|three
  · exact Or.inl (Or.inl one)
  · exact Or.inl (Or.inr (Or.inl two))
  · by_cases okay : AllowedThree (cut t k)
    · exact Or.inl (Or.inr (Or.inr ⟨okay,three⟩))
    · exact Or.inr (hard_end band unpaid okay (make_edge (a:=3) (by decide) three))

end CollatzCharacterBridge.Q81HardOrbit
