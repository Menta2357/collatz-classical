import Q81HardOrbit
import Q81MacroAnchor
import Q81MacroFiniteness

namespace CollatzCharacterBridge.Q81HardActivation

open StagedCylinder (Segment compose)
open Front4bQ81C7Next (X B67 pivotHistory)
open Front4bRowC7 (seed)
open A2FirstCrossingFusion (Paid)
open Q81PhaseThreeInjective (LimitedEdge PhaseEdge)
open Q81HardMacroGraph (SmallEdge Edge)
open Q81HardOrbit (cut Banded)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

private theorem target_nonzero {p q : Nat} (edge : SmallEdge p q) : q%3≠0 := by
  rcases edge with eq|eq|eq <;> omega

private theorem guardedPhase {v w p q : Nat} (before : SmallEdge v w) (last : SmallEdge w p)
    (edge : LimitedEdge p q) : PhaseEdge p q := by
  have wNz := target_nonzero before
  have pNz := target_nonzero last
  have pNotSeven : p%9≠7 := by
    rcases last with eq|eq|eq <;> omega
  rcases edge with one|two|three
  · exact Or.inl ⟨pNz,pNotSeven,one⟩
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr three)

private theorem ordinaryGraph {N : Nat} {raw : Nat→Nat} {i : Nat} (depth : 4≤i)
    (width : ∀ j, raw j<6*N) (small : ∀ j, SmallEdge (raw j) (raw (j+1)))
    (edge : LimitedEdge (raw i) (raw (i+1))) : Edge N (raw i) (raw (i+1)) := by
  have e0 := small (i-4)
  have e1 := small (i-3)
  have e2 := small (i-2)
  have e3 := small (i-1)
  rw [show i-4+1=i-3 by omega] at e0
  rw [show i-3+1=i-2 by omega] at e1
  rw [show i-2+1=i-1 by omega] at e2
  rw [show i-1+1=i by omega] at e3
  have guarded := guardedPhase e2 e3 edge
  exact Or.inl ⟨guarded,Q81HardMacroGraph.ordinary_not_hard (width (i-4)) e0 e1 e2 e3 guarded⟩

/-- Extends the historical rooted trajectory by its real odd returns,
parsing forbidden threes as paid or as noncolliding hard macros. -/
theorem no_banded {t : Nat} (unpaid : ¬Paid (seed t)) (band : Banded t) : False := by
  obtain ⟨r,root,anchor,oldWidth,oldSmall,oldGraph⟩ := Q81MacroAnchor.anchor t
  let raw (i : Nat) := orbit r i
  have shifted (i : Nat) : raw (8+i)=cut t i := by
    change orbit r (8+i)=orbit (X t) i
    rw [orbit_add,anchor]
  have width (i : Nat) : raw i<6*seed t := by
    by_cases earlier : i≤8
    · exact oldWidth i earlier
    rw [←show 8+(i-8)=i by omega,shifted]
    exact (band (i-8)).2
  have small (i : Nat) : SmallEdge (raw i) (raw (i+1)) := by
    by_cases earlier : i<8
    · exact oldSmall i earlier
    have left := shifted (i-8)
    have right := shifted (i-8+1)
    rw [show 8+(i-8)=i by omega] at left
    rw [show 8+(i-8+1)=i+1 by omega] at right
    rw [left,right]
    exact Q81HardOrbit.small_along band (i-8)
  apply Q81MacroFiniteness.impossible_raw (raw:=raw) root width
  intro i
  by_cases earlier : i<8
  · exact Or.inl (oldGraph i earlier)
  let k := i-8
  have eq : 8+k=i := by dsimp [k]; omega
  have left := shifted k
  have right := shifted (k+1)
  rw [eq] at left
  rw [show 8+(k+1)=i+1 by omega] at right
  rcases Q81HardOrbit.raw_parse band unpaid k with localEdge|⟨j,time,hard⟩
  · have fit : LimitedEdge (raw i) (raw (i+1)) := by rw [left,right]; exact localEdge
    exact Or.inl (ordinaryGraph (by omega : 4≤i) width small fit)
  · refine Or.inr ⟨8+j,by omega,Or.inr ?_⟩
    rw [shifted,right]
    exact hard

/-- Actual first overflow after any number of hard macros. -/
def FirstOverflow (t : Nat) : Prop :=
  ∃ k S C, (∀ i≤k, X t≤cut t i ∧ cut t i<6*seed t) ∧
    6*seed t≤cut t (k+1) ∧ cut t (k+1)<9*seed t ∧
    Segment (X t) (cut t k) k S C ∧ Segment (cut t k) (cut t (k+1)) 1 1 1 ∧
    Segment (seed t) (cut t (k+1)) (67+k+1) (106+S+1)
      (3*(3^k*B67+2^106*C)+2^(106+S))

private theorem firstAboveWithin (t n : Nat) (hit : ∃ k≤n, 6*seed t≤cut t k) :
    ∃ k, 6*seed t≤cut t k ∧ ∀ i<k, cut t i<6*seed t := by
  induction n with
  | zero =>
    obtain ⟨k,bound,high⟩ := hit
    exact ⟨k,high,fun i hi => by omega⟩
  | succ n ih =>
    by_cases earlier : ∃ k≤n, 6*seed t≤cut t k
    · exact ih earlier
    obtain ⟨k,le,high⟩ := hit
    have eq : k=n+1 := by
      by_cases small : k≤n
      · exact False.elim (earlier ⟨k,small,high⟩)
      · omega
    subst k
    exact ⟨n+1,high,fun i hi => by
      by_cases no : 6*seed t≤cut t i
      · exact False.elim (earlier ⟨i,by omega,no⟩)
      · omega⟩

/-- Both an interior hard block and any number of its recurrences are
covered by the finite-band argument. The remaining event is a first exit. -/
theorem activation_or_overflow (t : Nat) :
    Paid (seed t) ∨ (∃ limit, Q81ProtectedActivation.Lower t limit) ∨ FirstOverflow t := by
  obtain ⟨large,above,cap,_,origin⟩ := pivotHistory t
  by_cases paid : Paid (seed t)
  · exact Or.inl paid
  by_cases under : ∃ k, cut t k<X t
  · obtain ⟨k,small⟩ := under
    have pos : 0<k := by
      by_cases e : k=0
      · subst k; change X t<X t at small; omega
      · omega
    obtain ⟨S,C,tail⟩ := Q81WideActivation.localBook t k
    have full := compose origin tail
    exact Or.inr (Or.inl ⟨k,cut t k,k,S,C,pos,by omega,small,
      (B8ExactBalance.covers_iff tail).2 small,tail,full,
      Front4bB8Weak.consumeUnderThree (by omega) small (by omega)
        (Q81HardOrbit.cut_positive t k) (Q81HardOrbit.cut_odd t k) full⟩)
  have low (i : Nat) : X t≤cut t i := by
    by_cases small : cut t i<X t
    · exact False.elim (under ⟨i,small⟩)
    · omega
  by_cases high : ∃ k, 6*seed t≤cut t k
  · obtain ⟨n,hit⟩ := high
    obtain ⟨k,upper,early⟩ := firstAboveWithin t n ⟨n,by omega,hit⟩
    have pos : 0<k := by
      by_cases e : k=0
      · subst k; change 6*seed t≤X t at upper; omega
      · omega
    let j := k-1
    have eq : j+1=k := by dsimp [j]; omega
    obtain ⟨S,C,pre⟩ := Q81WideActivation.localBook t j
    obtain ⟨a,live,last⟩ := Q81HardOrbit.raw_edge t j
    rw [eq] at last
    have book := last.book
    have yCap := early j (by omega)
    have one : a=1 := by
      by_cases strong : 2≤a
      · have comp := Nat.mul_le_mul_right (cut t k)
          (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) strong)
        change 4*cut t k≤2^a*cut t k at comp
        rw [show 2^a*cut t k=3*cut t j+1 from book] at comp
        omega
      · omega
    rw [one] at last
    have oneBook : 2*cut t k=3*cut t j+1 := last.book
    have full : Segment (seed t) (cut t k) (67+j+1) (106+S+1)
        (3*(3^j*B67+2^106*C)+2^(106+S)) := by
      simpa only [Nat.pow_one,Nat.mul_one] using compose (compose origin pre) last
    exact Or.inr (Or.inr ⟨j,S,C,fun i hi => ⟨low i,early i (by omega)⟩,
      by rwa [eq],by rw [eq]; omega,pre,by rwa [eq],by rwa [eq]⟩)
  exact False.elim (no_banded paid (fun i => ⟨low i,by
    by_cases beyond : 6*seed t≤cut t i
    · exact False.elim (high ⟨i,beyond⟩)
    · omega⟩))

end CollatzCharacterBridge.Q81HardActivation
