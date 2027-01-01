import A1563Cut36

namespace CollatzResidualBase0Rank0A1563Cut36

open CollatzCharacterBridge.CoberturaInverted
open A1563Clock (Live Hit)
open A1563Cut36 (Family LocalExterior)

def Remaining0 : Prop := LocalExterior

theorem remaining_iff : CollatzResidualBase0Rank0A1563H4.Remaining0 ↔ Remaining0 :=
  A1563Cut36.local_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563H4.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ LocalExterior :=
  convergence_iff_remaining

theorem includesFamily {i : Nat} (h : A1563H4.Family i) : Family i :=
  A1563Cut36.includesFamily h

theorem away47 {i : Nat} (h : Family i) : ¬A1563Cut47.Row i :=
  A1563Cut36.away47 h

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬((Hit i ∨ A1563Cut47.Row i) ∨ A1563H4.Family i) ∧
      (((Hit i ∨ A1563Cut47.Row i) ∨ A1563H4.Family i) ∨ Family i)) ↔
      Live i ∧ ¬A1563H4.Family i ∧ Family i := by
  constructor
  · rintro ⟨hl, old, new⟩
    exact ⟨hl, fun hh => old (Or.inr hh), new.resolve_left old⟩
  · rintro ⟨hl, nh, hf⟩
    refine ⟨hl, ?_, Or.inr hf⟩
    rintro ((hit | row) | h4)
    · exact nh (A1563H4.includesHit hit)
    · exact away47 hf row
    · exact nh h4

theorem fresh38 : A1563Cut36.Gain 388950701595 :=
  A1563Cut36.fresh38

theorem fresh205 : A1563Cut36.Gain 1076145468955 ∧ A1563Cut36.u 15 % 256 = 205 ∧
    (1076145468955 : Nat) % 274877906944 ≠ 114072794651 :=
  A1563Cut36.fresh205

theorem pending3 : Live 3 ∧ ¬Hit 3 ∧ ¬A1563Cut47.Row 3 ∧ ¬A1563H4.Family 3 ∧ ¬Family 3 := by
  obtain ⟨hl, nh, nr, nh4⟩ := CollatzResidualBase0Rank0A1563H4.pending3
  exact ⟨hl, nh, nr, nh4, fun h => (by decide : (3 : Nat)%2048≠1563) (A1563Cut36.support h)⟩

end CollatzResidualBase0Rank0A1563Cut36
