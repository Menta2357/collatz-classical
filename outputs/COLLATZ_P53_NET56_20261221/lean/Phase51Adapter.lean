import CollatzResidualBase0Rank0P53R23Even

namespace Phase51Adapter
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (Live)
open R107Adaptive (Added135)
open Base0Variable620 (Path)

/-- The retained exterior after all phase-51 obligations have been removed. -/
def Rest51 : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i → i%2048≠51 → Transfer i

/-- Exact obligation left to a producer of the phase-51 selector. -/
def Selector : Prop :=
  ∀ i : Nat, Live i → ¬Added135 i →
    ¬Nexo51EightCuts.Covered i →
    ¬(Joint51.Extra i ∨ R23Label205.Family i) →
    i%2048=51 → Transfer i

theorem retained (rest : Rest51) {i : Nat}
    (hl : Live i) (ha : ¬Added135 i) (hp : i%2048≠51) : Transfer i :=
  rest i hl ha hp

/-- The old residual implies the retained exterior; this is used only in this direction. -/
theorem restOfParent (rem : CollatzResidualBase0Rank0P53R23Even.Remaining0) :
    Rest51 := by
  intro i hl ha hp
  apply rem i hl ha
  · intro hc
    exact hp (Dual51.oldPhase hc)
  · rintro (he | ⟨w,hw⟩)
    · exact hp (Joint51.is51 i he)
    · subst i
      unfold R23Label205.a R23EvenRule.a at hp
      omega

theorem parentOfRestAndSelector (rest : Rest51) (sel : Selector) :
    CollatzResidualBase0Rank0P53R23Even.Remaining0 := by
  intro i hl ha hc he
  by_cases hp : i%2048=51
  · exact sel i hl ha hc he hp
  · exact rest i hl ha hp

theorem remaining_iff_rest (sel : Rest51 → Selector) :
    CollatzResidualBase0Rank0P53R23Even.Remaining0 ↔ Rest51 :=
  ⟨restOfParent,fun rest => parentOfRestAndSelector rest (sel rest)⟩

theorem convergence_iff_rest (sel : Rest51 → Selector) :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest51 :=
  CollatzResidualBase0Rank0P53R23Even.convergence_iff_remaining.trans
    (remaining_iff_rest sel)

/-- The part of `Live` supplied by Safe, excluding exactly the historical targets. -/
theorem liveOfSafe {i : Nat} (hs : P53Three.Safe i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i)
    (old : ¬(CollatzResidualBase0Rank0P53Phase49.Prior i ∨
      P53Local49.Target i))
    (current : ¬P53Local521.Target i) : Live i := by
  have hu := P53Three.uOfSafe hs nd nf
  exact ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,old⟩,current⟩

/-- A source may be discharged independently or from the retained exterior. -/
def Source (i : Nat) : Prop :=
  Base0Direct27.Direct i ∨
  CollatzResidualBase0Rank0A11Favorable.Removed i ∨
  (P53Three.Safe i ∧
    ¬(CollatzResidualBase0Rank0P53Phase49.Prior i ∨ P53Local49.Target i) ∧
    ¬P53Local521.Target i ∧ i%2048≠1137 ∧ i%2048≠51)

theorem pay (rest : Rest51) {i : Nat} (src : Source i) : Transfer i := by
  rcases src with hd | hf | ⟨hs,ho,ht,h135,h51⟩
  · exact Base0Direct27.transfer i hd
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
  · by_cases hd : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i hd
    by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
    · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
    exact rest i (liveOfSafe hs hd hf ho ht)
      (fun h => h135 (Dual51.addedPhase h)) h51

/-- One physical meeting of both original arms closes a transfer outright. -/
theorem directMeet {a L k l o p c e : Nat} {leftWord rightWord : String}
    (left : Path (X a) k L o c leftWord)
    (right : Path (Y a) l L p e rightWord) : Transfer a :=
  fun hx => (P53Three.meeting left right).mp hx

/-- The source is paid in the forward X-to-Y direction, using both physical joins. -/
theorem paidPair {a b L R k1 k2 k3 k4 o1 o2 o3 o4 c1 c2 c3 c4 : Nat}
    {w1 w2 w3 w4 : String} (rest : Rest51) (src : Source b)
    (leftA : Path (X a) k1 L o1 c1 w1)
    (leftB : Path (X b) k2 L o2 c2 w2)
    (rightB : Path (Y b) k3 R o3 c3 w3)
    (rightA : Path (Y a) k4 R o4 c4 w4) : Transfer a := by
  intro hx
  have hxb := (P53Three.meeting leftA leftB).mp hx
  have hyb := (pay rest src) hxb
  exact (P53Three.meeting rightB rightA).mp hyb

end Phase51Adapter
