import P53Balance

namespace P53Balance
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open P53Local521 (rank weights)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Live (i : Nat) := P53Local521.Live i ∧ ¬P53Local521.Target i
def Negative (i : Nat) : Prop := ∃ s t, Has (X i) s ∧ Has (Y i) t ∧ s-t+4<0
def Priced (a j : Nat) := 4096*rank j < 729*rank a

theorem pending73 : Live 73 :=
  CollatzResidualBase0Rank0P53Phase55_57_69.pending73

theorem x73 : Has (X 73) (-9) := ⟨73,by decide +kernel,by decide +kernel⟩
theorem y73 : Has (Y 73) 5 := ⟨35,by decide +kernel,by decide +kernel⟩

theorem point73 : Transfer 73 := fun _ => ⟨35,by decide +kernel⟩
theorem neg73 : Negative 73 := ⟨-9,5,x73,y73,by decide⟩

theorem charge73 : Charge 73 (-10) := by
  intro s h
  have := unique h x73
  exact ⟨5,y73,by omega⟩

theorem negativeExcludes {i} (h : Negative i) : ¬Nonneg i := by
  obtain ⟨s,t,hs,ht,lt⟩ := h
  intro good
  obtain ⟨t',ht',ge⟩ := good s hs
  have := unique ht ht'
  omega

theorem certify {i k l : Nat} (x : orbit (X i) k=1) (y : orbit (Y i) l=1)
    (test : 0 ≤ score (X i) k - score (Y i) l + 4) : Nonneg i := by
  intro s h
  have eq := unique h (show Has (X i) (score (X i) k) from ⟨k,x,rfl⟩)
  exact ⟨_,⟨l,y,rfl⟩,eq.symm ▸ test⟩

theorem smallOdd {j : Nat} (odd : j%2=1) (le : j≤12) : Nonneg j := by
  have c : j=1 ∨ j=3 ∨ j=5 ∨ j=7 ∨ j=9 ∨ j=11 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify (k:=4) (l:=66) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=10) (l:=18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=9) (l:=55) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=11) (l:=27) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=13) (l:=51) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=10) (l:=26) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem weightFloor (j : Nat) : 2*j+1 ≤ rank j := by
  have h : 1 ≤ AutoRank.wt weights j := AutoRank.baseBound _ _
  have g := Nat.mul_le_mul_right (2*j+1) h
  rw [Nat.one_mul] at g
  exact g

theorem exactPrice73 : rank 73 = 147 := by decide +kernel

theorem ceiling73 {j : Nat} (ok : Priced 73 j) : j≤12 := by
  unfold Priced at ok
  rw [exactPrice73] at ok
  have := weightFloor j
  omega

/-- This covers an empty chain, repetitions, any number of intermediate
    sources and any finite pair of clocks at each meeting. -/
theorem obstruction73 {js} (chain : Route 73 js)
    (checks : ∀ j ∈ js, j%2=1 ∧ Priced 73 j) : False :=
  negativeExcludes neg73 (compose chain fun j h =>
    smallOdd (checks j h).1 (ceiling73 (checks j h).2))

theorem noCoverage521 :
    ¬ (∀ a, Live a → ∃ js, Route a js ∧ ∀ j ∈ js, j%2=1 ∧ Priced a j) := by
  intro all
  obtain ⟨js,chain,h⟩ := all 73 pending73
  exact obstruction73 chain h

/-- Repricing can only move the obstruction. A scheme which uses affine
    meetings on all internal calls and a well-founded relation requires
    an independently discharged negative terminal somewhere. -/
def Menu (base : Nat → Prop) (rel : Nat → Nat → Prop) :=
  ∀ a, Live a → base a ∨ ∃ js, Route a js ∧
    ∀ j ∈ js, base j ∨ (Live j ∧ rel j a)

theorem goodBase {a : Nat} (pay : Transfer a) (ok : ¬Negative a) : Nonneg a := by
  intro s hx
  obtain ⟨k,hk⟩ := pay (by obtain ⟨n,hn,_⟩ := hx; exact ⟨n,hn⟩)
  have hy : Has (Y a) (score (Y a) k) := ⟨k,hk,rfl⟩
  refine ⟨_,hy,?_⟩
  apply Int.le_of_not_gt
  exact fun lt => ok ⟨_,_,hx,hy,lt⟩

theorem needsNegativeBase (base : Nat → Prop) (rel : Nat → Nat → Prop)
    (wf : WellFounded rel) (pay : ∀ i, base i → Transfer i) (menu : Menu base rel) :
    ∃ i, base i ∧ Negative i := by
  apply Classical.byContradiction
  intro none
  have good : ∀ i, base i → Nonneg i :=
    fun i bi => goodBase (pay i bi) (fun n => none ⟨i,bi,n⟩)
  have covered : ∀ a, Live a → Nonneg a := by
    intro a
    induction a using wf.induction with
    | h a ih =>
      intro live
      rcases menu a live with terminal | ⟨js,r,valid⟩
      · exact good a terminal
      apply compose r
      intro j m
      exact (valid j m).elim (good j) (fun l => ih j l.2 l.1)
  exact negativeExcludes neg73 (covered 73 pending73)

theorem noPureAffineDescent (rel : Nat → Nat → Prop) (wf : WellFounded rel) :
    ¬Menu (fun _ => False) rel := by
  intro h
  obtain ⟨_,no,_⟩ := needsNegativeBase _ _ wf (fun _ b => b.elim) h
  exact no

end P53Balance
