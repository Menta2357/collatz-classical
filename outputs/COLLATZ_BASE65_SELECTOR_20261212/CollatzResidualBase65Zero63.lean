import Base65ZeroPaths
import Base65ZeroAdmission

namespace CollatzResidualBase65Zero63

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Remaining0)
open CollatzResidualK2Early (Former Early)
open CollatzResidualBase65RankOne (LiveBefore Covered)
open Base65ZeroAdmission (Guard OddClear)

theorem transferFamily (rem : Remaining0) (j : Nat)
    (guard : ¬4096 ∣ ((63+64*j)+1)) : Transfer (63+64*j) := by
  obtain ⟨hu,hv⟩ := Base65ZeroAdmission.sources rem j guard
  exact Base65ZeroPaths.transport j hu hv

theorem transfer_of_guard (rem : Remaining0) {i : Nat}
    (phase : Guard i) (reserve : ¬4096 ∣ i+1) : Transfer i := by
  have eq : i=63+64*(i/64) := by unfold Guard at phase; omega
  rw [eq] at reserve ⊢
  exact transferFamily rem _ reserve

theorem producer_facts (t : Nat) :
    DescensoPosterior.originalIndex t=215039+10616832*t ∧
    Guard (DescensoPosterior.originalIndex t) ∧
    (DescensoPosterior.originalIndex t+1)%4096=2048 := by
  unfold Guard DescensoPosterior.originalIndex Base65H0.seed Base65Nexo.seed
  omega

theorem transferProducer (rem : Remaining0) (t : Nat) :
    Transfer (DescensoPosterior.originalIndex t) := by
  obtain ⟨_,phase,reserve⟩ := producer_facts t
  apply transfer_of_guard rem phase
  intro blocked
  have zero := Nat.dvd_iff_mod_eq_zero.mp blocked
  rw [reserve] at zero
  omega

def Fresh (i : Nat) : Prop := Guard i ∧ LiveBefore i ∧ ¬Covered i

theorem fresh_iff (i : Nat) : Fresh i ↔ Guard i ∧ Eligible65 i ∧ OddClear i := by
  constructor
  · rintro ⟨phase, old, notRankOne⟩
    exact ⟨phase,(Base65ZeroAdmission.existed_iff i phase).mp ⟨old,notRankOne⟩⟩
  · rintro ⟨phase, eligible, clear⟩
    exact ⟨phase,(Base65ZeroAdmission.existed_iff i phase).mpr ⟨eligible,clear⟩⟩

theorem witness_fresh (r : Nat) : Fresh (DescensoPosterior.originalIndex (64+128*r)) :=
  Base65ZeroAdmission.witness_fresh r

def Remaining65 : Prop :=
  ∀ i, Former i → ¬Early i → ¬CollatzResidualBase65_956.Added i →
    ¬K2VecinosS4.Added i → ¬Covered i → ¬Guard i → Transfer i

theorem remaining_iff (rem : Remaining0) :
    CollatzResidualBase65RankOne.Remaining65 ↔ Remaining65 := by
  constructor
  · exact fun old i former noEarly no956 noS4 noRankOne _ => old i former noEarly no956 noS4 noRankOne
  · intro next i former noEarly no956 noS4 noRankOne
    by_cases phase : Guard i
    · have reserve : ¬4096 ∣ i+1 := former.2.1.2.1
      exact transfer_of_guard rem phase reserve
    · exact next i former noEarly no956 noS4 noRankOne phase

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ (Remaining0 ∧ Remaining65) :=
  CollatzResidualBase65RankOne.convergence_iff_remaining.trans (and_congr_right remaining_iff)

end CollatzResidualBase65Zero63
