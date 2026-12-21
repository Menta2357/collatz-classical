import Rank51
import Stress51R31R23Odd
import Stress51R7Total

namespace Joint51
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Dual51 Nexo51R7Total
open Nexo51R31R23Odd
open P53Balance (Live)
open Adaptive51 (origin)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem seven (v : Nat) (ih : IH (a v)) : Transfer (a v) := by
  by_cases ev : v%2=0
  · rw [show a v = Even.a (v/2) by unfold a Even.a; omega] at ih ⊢
    exact Even.pays _
      (ih _ ⟨Even.liveb _, Even.keptb _, by unfold Even.b; omega, Even.priceb _⟩)
      (ih _ ⟨Even.livef _, Even.keptf _, by unfold Even.f; omega, Even.pricef _⟩)
  · by_cases odd1 : v%4=1
    · rw [show a v = Odd1.a (v/4) by unfold a Odd1.a; omega] at ih ⊢
      exact Odd1.pays _
        (ih _ ⟨Odd1.liveb _, Odd1.keptb _, by unfold Odd1.b; omega, Odd1.priceb _⟩)
    · rw [show a v = Odd3.a (v/4) by unfold a Odd3.a; omega] at ih ⊢
      exact Odd3.pays _
        (ih _ ⟨Odd3.liveb _, Odd3.keptb _, by unfold Odd3.b; omega, Odd3.priceb _⟩)

def Extra (i : Nat) := Sector51.Extra i ∨ Added7 i ∨ Nexo51R31R23Odd.Added i

theorem is51 (i : Nat) (hh : Extra i) : i%2048=51 := by
  rcases hh with h|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact Sector51.phase _ h
  · unfold a; omega
  · unfold R31.a; omega
  · unfold R23Odd.a; omega

theorem select (i : Nat) (hh : Extra i) (ih : IH i) : Transfer i := by
  rcases hh with h|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩
  · exact Sector51.step _ h ih
  · exact seven u ih
  · exact R31.pays u (ih _ ⟨R31.liveb u, R31.keptb u, by unfold R31.b; omega, R31.priceb u⟩)
  · exact R23Odd.pays u (ih _ ⟨R23Odd.liveb u, R23Odd.keptb u, by unfold R23Odd.b; omega, R23Odd.priceb u⟩)

theorem allThree (v : Nat) :
    Extra (a v) ∧ Extra (Nexo51R11Total.a v) ∧ Extra (Nexo51R15Total.a v) :=
  ⟨Or.inr (Or.inl ⟨v,rfl⟩),Or.inl (Sector51.allR11 v),Or.inl (Sector51.allR15 v)⟩

theorem all31odd23 (v : Nat) : Extra (R31.a v) ∧ Extra (R23Odd.a v) :=
  ⟨Or.inr (Or.inr (Or.inl ⟨v,rfl⟩)),Or.inr (Or.inr (Or.inr ⟨v,rfl⟩))⟩

theorem disjoint (v w : Nat) :
    a v ≠ Nexo51R11Total.a w ∧ a v ≠ Wide51.a w ∧ Nexo51R11Total.a v ≠ Wide51.a w := by
  unfold a Nexo51R11Total.a Wide51.a
  omega

theorem withRank (i : Nat) (hi : Extra i)
    (ih : ∀ j, Rank51.Link j i → Live j → ¬R107Adaptive.Added135 j → j%2048≠51 → Transfer j) :
    Transfer i :=
  select i hi (fun j hj => ih j (Or.inr ⟨is51 i hi,hj⟩) hj.1 hj.2.1 hj.2.2.1)

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Rest Extra :=
  combine Extra is51 select

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Rest Extra :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff

theorem stillOpen (v : Nat) :
    let i := origin (2+55296*v)
    Live i ∧ ¬R107Adaptive.Added135 i ∧ ¬Nexo51EightCuts.Covered i ∧ ¬Extra i := by
  dsimp only
  obtain ⟨hl,ha,ho,hx⟩ := Sector51.stillOpen v
  refine ⟨hl,ha,ho,?_⟩
  rintro (h|⟨x,h⟩|⟨x,h⟩|⟨x,h⟩)
  · exact hx h
  · unfold origin a at h; omega
  · unfold origin R31.a at h; omega
  · unfold origin R23Odd.a at h; omega

end Joint51
