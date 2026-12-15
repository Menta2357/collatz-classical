import A1563P53J33Adapter
import A1563Cut34

namespace CollatzResidualBase0Rank0A1563J33P34

open CollatzCharacterBridge.CoberturaInverted
open A1563Clock (Live Hit Reserve)
open A1563P53J33Adapter (Old)
open CollatzResidualBase0Rank0A111431 (Outside)

def Added (i : Nat) : Prop := A1563Cut34.Family i ∨ A1563P53J33Adapter.Family i

def Remaining0 : Prop := Outside (fun i => Old i ∨ Added i)

theorem disjoint {i : Nat} (p34 : A1563Cut34.Family i) :
    ¬A1563P53J33Adapter.Family i := by
  intro j33
  obtain ⟨t, et⟩ := p34
  obtain ⟨n, en⟩ := j33
  unfold A1563Cut34.a at et
  unfold P53J33.a at en
  have p : i % 17179869184 = 10993579547 := by omega
  have j : i % 17179869184 = 3750016539 := by omega
  omega

theorem reserve_of_remaining (rem : Remaining0) : Reserve := by
  refine A11OrderedRestoration.restrictOutside ?_ rem
  intro i h
  rcases h with ((old | (((hit | row) | h4) | h36)) | (p34 | j33))
  · exact Or.inl old
  · exact Or.inr (A1563Clock.support hit)
  · exact Or.inr (A1563Cut47.support row)
  · exact Or.inr (A1563H4.support h4)
  · exact Or.inr (A1563Cut36.support h36)
  · exact Or.inr (A1563Cut34.support p34)
  · exact Or.inr (A1563P53J33Adapter.support j33)

theorem restoreP34 (rem : Remaining0) : A1563P53J33Adapter.LocalExterior := by
  intro i prior nf n443 n205 n343 n38 notOldJ33
  by_cases p34 : A1563Cut34.Family i
  · obtain ⟨t, rfl⟩ := p34
    exact A1563Cut34.transferFamily (reserve_of_remaining rem) t
  · exact rem i prior nf n443 n205 n343 n38
      (fun h => h.elim (fun old => notOldJ33 (Or.inl old))
        (fun added => added.elim p34 (fun j33 => notOldJ33 (Or.inr j33))))

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0A1563Cut36.Remaining0 :=
  A1563P53J33Adapter.restore (restoreP34 rem)

theorem remaining_iff : CollatzResidualBase0Rank0A1563Cut36.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A1563Cut36.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔ Outside (fun i => Old i ∨ Added i) :=
  convergence_iff_remaining

theorem exact_delta (i : Nat) :
    (Live i ∧ ¬Old i ∧ (Old i ∨ Added i)) ↔ Live i ∧ ¬Old i ∧ Added i := by
  constructor
  · rintro ⟨hl, old, joint⟩
    exact ⟨hl, old, joint.resolve_left old⟩
  · rintro ⟨hl, old, added⟩
    exact ⟨hl, old, Or.inr added⟩

private theorem gainP34 {i : Nat} (h : A1563Cut34.Gain i) :
    Live i ∧ ¬Old i ∧ Added i := by
  obtain ⟨hl, nh, nr, nh4, nh36, p34⟩ := h
  refine ⟨hl, ?_, Or.inl p34⟩
  rintro (old | (((hit | row) | h4) | h36))
  · exact old.elim hl.2.1 hl.2.2
  · exact nh hit
  · exact nr row
  · exact nh4 h4
  · exact nh36 h36

theorem fresh1 : Live 28173448731 ∧ ¬Old 28173448731 ∧ Added 28173448731 :=
  gainP34 A1563Cut34.fresh1

theorem fresh797 : (Live 3240808986139 ∧ ¬Old 3240808986139 ∧ Added 3240808986139) ∧
    A1563Cut34.u 188 % 2048 = 797 :=
  ⟨gainP34 A1563Cut34.fresh797.1, A1563Cut34.fresh797.2⟩

theorem fresh1917 : (Live 560749393435 ∧ ¬Old 560749393435 ∧ Added 560749393435) ∧
    A1563Cut34.u 32 % 2048 = 1917 :=
  ⟨gainP34 A1563Cut34.fresh1917.1, A1563Cut34.fresh1917.2⟩

theorem fresh0 : Live (P53J33.a 0) ∧ ¬Old (P53J33.a 0) ∧ Added (P53J33.a 0) := by
  obtain ⟨hl, old, j33⟩ := A1563P53J33Adapter.fresh0
  exact ⟨hl, old, Or.inr j33⟩

theorem pending3 : Live 3 ∧ ¬(Old 3 ∨ Added 3) := by
  obtain ⟨hl, nh, nr, nh4, nh36⟩ := CollatzResidualBase0Rank0A1563Cut36.pending3
  refine ⟨hl, ?_⟩
  rintro ((old | (((hit | row) | h4) | h36)) | (p34 | j33))
  · exact old.elim hl.2.1 hl.2.2
  · exact nh hit
  · exact nr row
  · exact nh4 h4
  · exact nh36 h36
  · exact (by decide : (3 : Nat) % 2048 ≠ 1563) (A1563Cut34.support p34)
  · exact (by decide : (3 : Nat) % 2048 ≠ 1563) (A1563P53J33Adapter.support j33)

end CollatzResidualBase0Rank0A1563J33P34
