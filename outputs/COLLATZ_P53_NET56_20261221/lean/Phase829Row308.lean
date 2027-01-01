import Phase829Even

namespace Phase829Row308
open CollatzCharacterBridge.CoberturaInverted
open Phase829Books

def emitter (u : Nat) : Nat := 39+2048*u

/-- Both replacement leaves satisfy the original factor 729/4096 from phase 39. -/
theorem price1 (u : Nat) : P53Balance.NewDown (emitter u) (row308_s1 u) := by
  have h := AutoRank.sound P53Balance.weights522
    (⟨39,2048,3237,165888⟩ : Four.Row) (by decide +kernel) u
  change P53Balance.NewDown (emitter u) (row308_s1 u) at h
  exact h

theorem price2 (u : Nat) : P53Balance.NewDown (emitter u) (row308_s2 u) := by
  have h := AutoRank.sound P53Balance.weights522
    (⟨39,2048,29139,1492992⟩ : Four.Row) (by decide +kernel) u
  change P53Balance.NewDown (emitter u) (row308_s2 u) at h
  exact h

/-- Local replacement for the one old edge. No historical exterior is used. -/
theorem reconstruct (u : Nat)
    (p1 : Transfer (row308_s1 u)) (p2 : Transfer (row308_s2 u)) :
    Transfer (row308_a u) := by
  intro hx
  have h1 := (P53Three.meeting (row308_p0 u) (row308_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (row308_p2 u) (row308_p3 u)).mp h2
  have h4 := p2 h3
  exact (P53Three.meeting (row308_p4 u) (row308_p5 u)).mp h4

theorem fromPricedLeaves (u : Nat)
    (ih : ∀ j : Nat, P53Balance.NewDown (emitter u) j → Transfer j) :
    Transfer (row308_a u) :=
  reconstruct u (ih _ (price1 u)) (ih _ (price2 u))

theorem fromCommonExterior (rest : Phase829.Rest829) (u : Nat) :
    Transfer (row308_a u) :=
  reconstruct u (Phase829.pay rest (Phase829Sources.row308_source1 u))
    (Phase829.pay rest (Phase829Sources.row308_source2 u))

end Phase829Row308
