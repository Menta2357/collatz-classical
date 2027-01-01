import Base0Rank2Partial

namespace CollatzResidualBase0Rank2Partial

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32)
open CollatzResidualBase0Inversion95 (Nexo Monks)

def Excluded (i : Nat) : Prop :=
  i%96=58 ∨ i%96=66 ∨ i%96=82 ∨ i%192=34 ∨ i%768=394

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → ¬Excluded i → Transfer i

theorem families_disjoint (i : Nat) :
    (i%96=58 → i%96≠66 ∧ i%96≠82 ∧ i%192≠34 ∧ i%768≠394) ∧
    (i%96=66 → i%96≠82 ∧ i%192≠34 ∧ i%768≠394) ∧
    (i%96=82 → i%192≠34 ∧ i%768≠394) ∧
    (i%192=34 → i%768≠394) := by
  omega

theorem excluded_phase {i : Nat} (hit : Excluded i) : i%4=2 ∧ i%8=2 := by
  unfold Excluded at hit
  omega

theorem outside01 (rem : Remaining0) : Base0Rank2Partial.Outside01 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh noRank2
  exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh
    (fun hit => noRank2 (excluded_phase hit).1)

theorem transferExcluded (rem : Base0Rank2Partial.Outside01) {i : Nat}
    (hit : Excluded i) : Transfer i := by
  rcases hit with h | h | h | h | h
  · rw [show i=58+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer58mod96 rem (i/96)
  · rw [show i=66+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer66 rem (i/96)
  · rw [show i=82+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer82mod96 rem (i/96)
  · rw [show i=34+192*(i/192) by omega]
    exact Base0Rank2Partial.transfer34 rem (i/192)
  · rw [show i=394+768*(i/768) by omega]
    exact Base0Rank2Partial.transfer394 rem (i/768)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank02.Remaining0 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh
  by_cases hit : Excluded i
  · exact transferExcluded (outside01 rem) hit
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh hit

theorem remaining_iff : CollatzResidualBase0Rank02.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh _
    exact old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noRankHigh
  · exact restore

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank02.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → ¬Excluded i → Transfer i) :=
  convergence_iff_remaining

private theorem noPrefix26 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%32=26) : False := by
  cases pre <;> omega

theorem fresh58 :
    LowRank 58 ∧ Eligible0 58 ∧ ¬Removed 58 ∧ 58%32≠15 ∧
      ¬Base0Direct27.Direct 58 ∧ ¬Nexo 58 ∧ ¬Monks 58 ∧
      (¬∃ j, 58=6+96*j) ∧ 58%128≠84 ∧ 58%32≠6 ∧ 58%8≠6 ∧ Excluded 58 := by
  refine ⟨⟨2,15,by decide,by decide,by decide⟩, ?_, ?_, by decide, ?_, ?_, ?_,
    ?_, by decide, by decide, by decide, Or.inl (by decide)⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m,h⟩
      omega
    · rintro ⟨m,h⟩
      omega
    · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
  · intro hit
    have := support32 hit
    omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact noPrefix26 pre (by decide)
  · intro hit
    have := CollatzResidualBase0Six84.nexo_in_phase84 hit
    omega
  · intro hit
    have := CollatzResidualBase0Six84.monks_in_phase84 hit
    omega
  · rintro ⟨j,h⟩
    omega

end CollatzResidualBase0Rank2Partial
