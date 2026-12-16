import Front4bRechargeReturn

namespace CollatzCharacterBridge.Front4bMarkedInverse

open StagedCylinder (Segment)

inductive Mark where
  | a
  | m

/-- Each letter retains the physical segment and the exact local book. -/
def MarkedStep : Mark → Nat → Nat → Prop
  | .a, x, y => Segment x y 2 3 5
  | .m, x, y => Segment x y 7 11 3767

private theorem residueFromBook {n a b x z inverse residue : Nat}
    (book : a*x=n*z+b) (invertible : (inverse*a)%n=1)
    (constant : (inverse*b)%n=residue) : x%n=residue := by
  have scaled := congrArg (fun t : Nat => (inverse*t)%n) book
  change (inverse*(a*x))%n=(inverse*(n*z+b))%n at scaled
  rw [← Nat.mul_assoc inverse a x, Nat.mul_add, ← Nat.mul_assoc inverse n z,
    Nat.mul_comm inverse n, Nat.mul_assoc n inverse z, Nat.mul_add_mod] at scaled
  have cancel : ((inverse*a)*x)%n=x%n := by
    rw [Nat.mul_mod, invertible, Nat.one_mul, Nat.mod_mod]
  rw [cancel, constant] at scaled
  exact scaled

theorem imageA {x y : Nat} (step : MarkedStep .a x y) : y%9=4 :=
  residueFromBook (inverse:=8) step.book (by decide) (by decide)

theorem imageM {x y : Nat} (step : MarkedStep .m x y) : y%2187=1090 :=
  residueFromBook (inverse:=236) step.book (by decide) (by decide)

private theorem reduceNine {y r : Nat} (h : y%2187=r) : y%9=r%9 := by
  have reduced := congrArg (fun t : Nat => t%9) h
  change (y%2187)%9=r%9 at reduced
  rwa [Nat.mod_mod_of_dvd y (by decide : 9 ∣ 2187)] at reduced

/-- The terminal identifies both the source and the final letter. -/
theorem predecessorUnique {x x' y : Nat} {left right : Mark}
    (first : MarkedStep left x y) (second : MarkedStep right x' y) :
    x=x' ∧ left=right := by
  cases left <;> cases right
  · have h := first.book
    have h' := second.book
    change 8*y=9*x+5 at h
    change 8*y=9*x'+5 at h'
    exact ⟨by omega, rfl⟩
  · have hm : y%9=1 := reduceNine (imageM second)
    exact False.elim ((by decide : (4:Nat)≠1) ((imageA first).symm.trans hm))
  · have hm : y%9=1 := reduceNine (imageM first)
    exact False.elim ((by decide : (4:Nat)≠1) ((imageA second).symm.trans hm))
  · have h := first.book
    have h' := second.book
    change 2048*y=2187*x+3767 at h
    change 2048*y=2187*x'+3767 at h'
    exact ⟨by omega, rfl⟩

/-- Both physical marked blocks strictly increase their endpoints. -/
theorem markedStepIncreases {x y : Nat} {l : Mark} (step : MarkedStep l x y) : x<y := by
  cases l with
  | a =>
      have book := step.book
      change 8*y=9*x+5 at book
      omega
  | m =>
      have book := step.book
      change 2048*y=2187*x+3767 at book
      omega

def NoMarkedPredecessor (x : Nat) : Prop :=
  ∀ {l : Mark} {source : Nat}, ¬ MarkedStep l source x

/-- The three last-seven-return books from the short E1 exits. -/
inductive ShortExit : Nat → Prop where
  | zeroTwos {y x : Nat} : Segment y x 7 12 3709 → ShortExit x
  | oneTwo {y x : Nat} : Segment y x 7 12 3259 → ShortExit x
  | twoTwos {y x : Nat} : Segment y x 7 13 5843 → ShortExit x

theorem shortExitResidues {x : Nat} (entry : ShortExit x) :
    x%2187=262 ∨ x%2187=1837 ∨ x%2187=1378 := by
  cases entry with
  | zeroTwos history =>
      exact Or.inl (residueFromBook (inverse:=118) history.book (by decide) (by decide))
  | oneTwo history =>
      exact Or.inr (Or.inl (residueFromBook (inverse:=118) history.book (by decide) (by decide)))
  | twoTwos history =>
      exact Or.inr (Or.inr (residueFromBook (inverse:=59) history.book (by decide) (by decide)))

theorem shortExitHasNoPredecessor {x : Nat} (entry : ShortExit x) : NoMarkedPredecessor x := by
  intro l source incoming
  have residue := shortExitResidues entry
  cases l with
  | a =>
      have modNine : x%9=1 := by
        rcases residue with h | h | h <;> exact reduceNine h
      exact (by decide : (4:Nat)≠1) ((imageA incoming).symm.trans modNine)
  | m =>
      have expected := imageM incoming
      rcases residue with h | h | h <;> omega

/-- A physical chain, storing its letters in reverse chronological order. -/
inductive Reach (start : Nat) : Nat → List Mark → Prop where
  | nil : Reach start start []
  | snoc {x y : Nat} {walked : List Mark} {l : Mark} :
      Reach start x walked → MarkedStep l x y → Reach start y (l::walked)

theorem reachHeight {root target : Nat} {path : List Mark} (history : Reach root target path) :
    root≤target := by
  induction history with
  | nil => exact Nat.le_refl _
  | snoc _ step ih => exact Nat.le_trans ih (Nat.le_of_lt (markedStepIncreases step))

/-- Every all-marked source reaching the endpoint equals an original checkpoint. -/
theorem markedSourceOnOriginal {root target source : Nat} {path alternative : List Mark}
    (rootGuard : NoMarkedPredecessor root) (original : Reach root target path)
    (fromSource : Reach source target alternative) :
    ∃ removed kept : List Mark, path=removed++kept ∧ Reach root source kept := by
  induction original generalizing alternative with
  | nil =>
      cases fromSource with
      | nil => exact ⟨[], [], rfl, .nil⟩
      | snoc _ last => exact False.elim (rootGuard last)
  | snoc earlier last ih =>
      cases fromSource with
      | nil => exact ⟨[], _, rfl, .snoc earlier last⟩
      | snoc shorter otherLast =>
          obtain ⟨rfl, rfl⟩ := predecessorUnique last otherLast
          obtain ⟨removed, kept, split, originalSource⟩ := ih shorter
          exact ⟨_::removed, kept, congrArg (List.cons _) split, originalSource⟩

/-- Two chains of arbitrary lengths with predecessor-free roots coincide. -/
theorem rootedChainsUnique {root otherRoot target : Nat} {path alternative : List Mark}
    (rootGuard : NoMarkedPredecessor root) (otherGuard : NoMarkedPredecessor otherRoot)
    (original : Reach root target path) (fromOther : Reach otherRoot target alternative) :
    root=otherRoot ∧ path=alternative := by
  induction original generalizing alternative with
  | nil =>
      cases fromOther with
      | nil => exact ⟨rfl, rfl⟩
      | snoc _ last => exact False.elim (rootGuard last)
  | snoc _ last ih =>
      cases fromOther with
      | nil => exact False.elim (otherGuard last)
      | snoc shorter otherLast =>
          obtain ⟨rfl, rfl⟩ := predecessorUnique last otherLast
          obtain ⟨sameRoot, rfl⟩ := ih shorter
          exact ⟨sameRoot, rfl⟩

/-- The height hypothesis concerns checkpoints of the given marked path and the same N. -/
theorem noMarkedSourceBelow {N root target source : Nat} {path alternative : List Mark}
    (entry : ShortExit root) (original : Reach root target path)
    (above : ∀ {x removed kept}, path=removed++kept → Reach root x kept → N≤x)
    (smaller : source<N) : ¬ Reach source target alternative := by
  intro fromSource
  obtain ⟨_, _, split, originalSource⟩ :=
    markedSourceOnOriginal (shortExitHasNoPredecessor entry) original fromSource
  exact (Nat.not_le_of_gt smaller) (above split originalSource)

/-- It suffices to compare the short exit itself with the original seed. -/
theorem noMarkedSourceBelowAtShortExit {N root target source : Nat} {path alternative : List Mark}
    (entry : ShortExit root) (original : Reach root target path) (height : N≤root)
    (smaller : source<N) : ¬ Reach source target alternative := by
  apply noMarkedSourceBelow entry original _ smaller
  intro _ _ _ _ history
  exact Nat.le_trans height (reachHeight history)

end CollatzCharacterBridge.Front4bMarkedInverse

#print axioms CollatzCharacterBridge.Front4bMarkedInverse.imageA
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.imageM
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.predecessorUnique
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.markedStepIncreases
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.shortExitResidues
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.shortExitHasNoPredecessor
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.reachHeight
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.markedSourceOnOriginal
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.rootedChainsUnique
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.noMarkedSourceBelow
#print axioms CollatzCharacterBridge.Front4bMarkedInverse.noMarkedSourceBelowAtShortExit
