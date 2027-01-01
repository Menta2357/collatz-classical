import A1563H4
import CollatzResidualBase0Rank0A1563Cut47

namespace CollatzResidualBase0Rank0A1563H4

open CollatzCharacterBridge.CoberturaInverted
open A1563Clock (Live Hit)
open A1563H4 (Family LocalExterior)

def Remaining0 : Prop := LocalExterior

theorem remaining_iff : CollatzResidualBase0Rank0A1563Cut47.Remaining0 ↔ Remaining0 :=
  A1563H4.local_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563Cut47.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ LocalExterior :=
  convergence_iff_remaining

theorem includesHit {i : Nat} (h : Hit i) : Family i :=
  A1563H4.includesHit h

theorem away47 {i : Nat} (h : Family i) : ¬A1563Cut47.Row i :=
  A1563H4.away47 h

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬(Hit i ∨ A1563Cut47.Row i) ∧ ((Hit i ∨ A1563Cut47.Row i) ∨ Family i)) ↔
      Live i ∧ ¬Hit i ∧ Family i := by
  constructor
  · rintro ⟨hl, old, new⟩
    exact ⟨hl, fun hh => old (Or.inl hh), new.resolve_left old⟩
  · rintro ⟨hl, nh, hf⟩
    exact ⟨hl, fun h => h.elim nh (away47 hf), Or.inr hf⟩

theorem freshH4 :
    Live 152066978843032188925467 ∧ ¬Hit 152066978843032188925467 ∧
    ¬A1563Cut47.Row 152066978843032188925467 ∧ Family 152066978843032188925467 :=
  A1563H4.freshH4

theorem pending3 : Live 3 ∧ ¬Hit 3 ∧ ¬A1563Cut47.Row 3 ∧ ¬Family 3 := by
  obtain ⟨hl, nh, nr⟩ := CollatzResidualBase0Rank0A1563Cut47.pending3
  exact ⟨hl, nh, nr, fun h => (by decide : (3 : Nat)%2048≠1563) (A1563H4.support h)⟩

end CollatzResidualBase0Rank0A1563H4
