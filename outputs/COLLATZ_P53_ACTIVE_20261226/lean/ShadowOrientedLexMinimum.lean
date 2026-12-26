import ShadowOrientedTernaryBroad17
namespace ShadowOrientedLexMinimum
open ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000

/-- Refine the physical bad-arm minimum by its index at equal value.
    This implies the historical physical minimum, without changing weights. -/
def LexMinimum (a : Nat) (r : Bool) : Prop :=
  Minimal a r ∧ ∀ b s, Bad b s → value a r=value b s → a≤b

theorem hasLex {a r} (bad : Bad a r) : ∃ b s, LexMinimum b s := by
  obtain ⟨b,s,H⟩ := hasMinimum a r bad
  let v := value b s
  have P : ∀ j, ∀ q, Bad j q → value j q=v → ∃ x z,
      Bad x z ∧ value x z=v ∧ (∀ y t, Bad y t → value y t=v → x≤y) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro q B eq
      by_cases existsLower : ∃ y t, Bad y t ∧ value y t=v ∧ y<j
      · obtain ⟨y,t,Y,ey,lt⟩ := existsLower
        exact ih y lt t Y ey
      · refine ⟨j,q,B,eq,?_⟩
        intro y t Y ey
        apply Classical.byContradiction
        intro ht
        exact existsLower ⟨y,t,Y,ey,by omega⟩
  obtain ⟨x,z,B,eq,L⟩ := P b s H.1 rfl
  refine ⟨x,z,⟨B,?_⟩,?_⟩
  · intro j q J
    have V := H.2 j q J
    rw [eq]
    exact V
  · intro j q J E
    exact L j q J (E.symm.trans eq)

theorem payF {a r j} (h : LexMinimum a r)
    (lt : Y j<value a r ∨ (Y j=value a r ∧ j<a)) : Transfer j := by
  intro hx
  apply Classical.byContradiction
  intro nh
  have B : Bad j false := ⟨hx,nh⟩
  have M := h.1.2 j false B
  change value a r≤Y j at M
  rcases lt with l|⟨e,l⟩
  · omega
  · have L := h.2 j false B e.symm
    omega

theorem payR {a r j} (h : LexMinimum a r)
    (lt : X j<value a r ∨ (X j=value a r ∧ j<a)) :
    Converges (Y j) → Converges (X j) := by
  intro hy
  apply Classical.byContradiction
  intro nh
  have B : Bad j true := ⟨hy,nh⟩
  have M := h.1.2 j true B
  change value a r≤X j at M
  rcases lt with l|⟨e,l⟩
  · omega
  · have L := h.2 j true B e.symm
    omega

theorem biLower {a r j} (h : LexMinimum a r) (jlt : j<a) (vle : Y j≤value a r) :
    ShadowOrientedHeightLadder.Bi j := by
  have xl : X j<Y j := by unfold X Y; omega
  exact ⟨payF h (by omega),payR h (Or.inl (by omega))⟩

theorem sufficient (exclude : ∀ a r, ¬LexMinimum a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply CompressionDelta.convergence_iff_remaining.mpr
  intro i _ _ hx
  apply Classical.byContradiction
  intro nh
  obtain ⟨a,r,h⟩ := hasLex (show Bad i false from ⟨hx,nh⟩)
  exact exclude a r h

theorem preservesBroad17 (t : Nat) (r : Bool) : ¬LexMinimum (17+72*t) r :=
  fun h => ShadowOrientedTernaryBroad17.exclude t r h.1

end ShadowOrientedLexMinimum
