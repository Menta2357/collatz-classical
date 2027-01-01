import Phase829Incoming

namespace Phase829Operational
open CollatzCharacterBridge.CoberturaInverted
open Phase829Books

/-- The caller needs an induction hypothesis only for admitted, retained leaves. -/
def Restricted (origin : Nat) : Prop :=
  ∀ j : Nat, P53Balance.Live j → ¬R107Adaptive.Added135 j →
    j%2048≠51 → j%2048≠1569 → ¬Phase829.Removed j →
    P53Balance.NewDown origin j → Transfer j

theorem pay {origin i : Nat} (ih : Restricted origin)
    (src : Phase829.Source i) (price : P53Balance.NewDown origin i) : Transfer i := by
  obtain ⟨⟨⟨hs,h1569⟩,hblock⟩,h829⟩ := src
  rcases hs with hd | hf | ⟨safe,old,current,h1137,h51⟩
  · exact Base0Direct27.transfer i hd
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
  · by_cases hd : Base0Direct27.Direct i
    · exact Base0Direct27.transfer i hd
    by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
    · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved hf
    exact ih i (Phase51Adapter.liveOfSafe safe hd hf old current)
      (fun h => h1137 (Dual51.addedPhase h)) h51 h1569
      (by intro hr; rcases hr with hb | he; exact hblock hb; exact h829 he) price

/-- Replaces exactly row 308, charging both leaves to its original emitter. -/
theorem row308 (u : Nat) (ih : Restricted (Phase829Row308.emitter u)) :
    Transfer (row308_a u) :=
  Phase829Row308.reconstruct u
    (pay ih (Phase829Sources.row308_source1 u) (Phase829Row308.price1 u))
    (pay ih (Phase829Sources.row308_source2 u) (Phase829Row308.price2 u))

end Phase829Operational
