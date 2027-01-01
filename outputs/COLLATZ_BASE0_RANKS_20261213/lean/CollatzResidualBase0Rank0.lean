import CollatzResidualBase0Rank01
import Base0Rank1Complete

namespace CollatzResidualBase0Rank0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Rank1_128 (Outside0)

private theorem phase4 (rem : Outside0) {i : Nat} (phase : i%96=4) :
    Transfer i := by
  have split : i%288=4 ∨ i%288=196 ∨ i%288=100 := by omega
  rcases split with h | h | h
  · rw [show i=4+288*(i/288) by omega]
    exact Base0Rank1Complete.transfer4_288 rem (i/288)
  · rw [show i=196+288*(i/288) by omega]
    exact Base0Rank1Complete.transfer196_288 rem (i/288)
  · by_cases shortcut : i%192=100
    · rw [show i=100+192*(i/192) by omega]
      exact Base0Rank1Complete.transfer100_192 rem (i/192)
    have tail : i%576=388 := by omega
    have split' : i%1728=388 ∨ i%1728=964 ∨ i%1728=1540 := by omega
    rcases split' with h' | h' | h'
    · rw [show i=388+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer388_1728 rem (i/1728)
    · rw [show i=964+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer964_1728 rem (i/1728)
    · rw [show i=1540+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer1540_1728 rem (i/1728)

private theorem phase36 (rem : Outside0) {i : Nat} (phase : i%96=36) :
    Transfer i := by
  have split : i%288=36 ∨ i%288=228 ∨ i%288=132 := by omega
  rcases split with h | h | h
  · rw [show i=36+288*(i/288) by omega]
    exact Base0Rank1Complete.transfer36_288 rem (i/288)
  · rw [show i=228+288*(i/288) by omega]
    exact Base0Rank1Complete.transfer228_288 rem (i/288)
  · by_cases shortcut : i%192=36
    · rw [show i=36+192*(i/192) by omega]
      exact Base0Rank1Complete.transfer36_192 rem (i/192)
    have tail : i%576=132 := by omega
    have split' : i%1728=132 ∨ i%1728=708 ∨ i%1728=1284 := by omega
    rcases split' with h' | h' | h'
    · rw [show i=132+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer132_1728 rem (i/1728)
    · rw [show i=708+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer708_1728 rem (i/1728)
    · rw [show i=1284+1728*(i/1728) by omega]
      exact Base0Rank1Complete.transfer1284_1728 rem (i/1728)

private theorem phase64 (rem : Outside0) {i : Nat} (phase : i%96=64) : Transfer i := by
  have split : i%384=160 ∨ i%384=352 ∨ i%384=256 ∨ i%384=64 := by omega
  rcases split with h | h | h | h
  · rw [show i=160+384*(i/384) by omega]
    exact Base0Rank1Complete.transfer160_384 rem (i/384)
  · rw [show i=352+384*(i/384) by omega]
    exact Base0Rank1Complete.transfer352_384 rem (i/384)
  · rw [show i=128*(i/128) by omega]
    exact Base0Rank1_128.transfer128 rem (i/128)
  · have split' : i%1152=64 ∨ i%1152=448 ∨ i%1152=832 := by omega
    rcases split' with h' | h' | h'
    · rw [show i=64+1152*(i/1152) by omega]
      exact Base0Rank1Complete.transfer64_1152 rem (i/1152)
    · rw [show i=448+1152*(i/1152) by omega]
      exact Base0Rank1Complete.transfer448_1152 rem (i/1152)
    · rw [show i=832+1152*(i/1152) by omega]
      exact Base0Rank1Complete.transfer832_1152 rem (i/1152)

theorem transferRank1 (rem : Outside0) {i : Nat} (rank : i%4=0)
    (ternary : (i+1)%3≠0) : Transfer i := by
  have phases : i%96=0 ∨ i%96=4 ∨ i%96=12 ∨ i%96=16 ∨ i%96=24 ∨ i%96=28 ∨ i%96=36 ∨ i%96=40 ∨
      i%96=48 ∨ i%96=52 ∨ i%96=60 ∨ i%96=64 ∨ i%96=72 ∨ i%96=76 ∨ i%96=84 ∨ i%96=88 := by omega
  rcases phases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Base0Rank1_128.transferDiv96 rem i ⟨i/96, by omega⟩
  · exact phase4 rem h
  · rw [show i=12+96*(i/96) by omega]
    exact Base0Rank1_128.transfer12_96 rem (i/96)
  · rw [show i=16+96*(i/96) by omega]
    exact Base0Rank1Complete.transfer16_96 rem (i/96)
  · rw [show i=24+96*(i/96) by omega]
    exact Base0Rank1_128.transfer24_96 rem (i/96)
  · rw [show i=28+96*(i/96) by omega]
    exact Base0Rank1Complete.transfer28_96 rem (i/96)
  · exact phase36 rem h
  · rw [show i=40+96*(i/96) by omega]
    exact Base0Rank1_128.transfer40_96 rem (i/96)
  · rw [show i=48+96*(i/96) by omega]
    exact Base0Rank1Complete.transfer48_96 rem (i/96)
  · rw [show i=52+96*(i/96) by omega]
    exact Base0Rank1_128.transfer52_96 rem (i/96)
  · rw [show i=60+96*(i/96) by omega]
    exact Base0Rank1Complete.transfer60_96 rem (i/96)
  · exact phase64 rem h
  · rw [show i=72+96*(i/96) by omega]
    exact Base0Rank1_128.transfer72_96 rem (i/96)
  · rw [show i=76+96*(i/96) by omega]
    exact Base0Rank1Complete.transfer76_96 rem (i/96)
  · rw [show i=84+96*(i/96) by omega]
    exact Base0Rank1_128.transfer84_96 rem (i/96)
  · rw [show i=88+96*(i/96) by omega]
    exact Base0Rank1_128.transfer88_96 rem (i/96)

theorem restore (rem : Outside0) : Base0Rank2Partial.Outside01 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigher noTwo
  by_cases odd : i%2=1
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigher odd
  · have ternary : (i+1)%3≠0 := by
      intro excluded
      exact eligible.1 ⟨(i+1)/3, by omega⟩
    exact transferRank1 rem (by omega) ternary

theorem remaining_iff : Base0Rank2Partial.Outside01 ↔ Outside0 := by
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigher odd
    exact old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigher (by omega)
  · exact restore

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Base0Rank1_128.Outside0 :=
  CollatzResidualBase0Rank01.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → i%2=1 → Transfer i) :=
  convergence_iff_remaining

theorem convergence_iff_odd :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i → Transfer i) := by
  apply convergence_iff_remaining.trans
  constructor
  · intro rem i odd eligible no15 noDirect
    refine rem i ⟨0,i+2,by decide,by omega,by simp⟩ eligible ?_ no15 noDirect
      ?_ ?_ ?_ (by omega) (by omega) (by omega) odd
    · intro hit
      have := support32 hit
      omega
    · intro hit
      have := CollatzResidualBase0Six84.nexo_in_phase84 hit
      omega
    · intro hit
      have := CollatzResidualBase0Six84.monks_in_phase84 hit
      omega
    · rintro ⟨j,h⟩
      omega
  · intro rem i _ eligible _ no15 noDirect _ _ _ _ _ _ odd
    exact rem i odd eligible no15 noDirect

private theorem noPrefix24 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%32=24) : False := by
  cases pre <;> omega

theorem fresh24 (j : Nat) :
    let i := 24+96*j
    LowRank i ∧ Eligible0 i ∧ ¬Removed i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Nexo i ∧ ¬Monks i ∧ (¬∃ k, i=6+96*k) ∧ i%128≠84 ∧ i%32≠6 ∧
      i%8≠6 ∧ i%4≠2 ∧ i%2≠1 := by
  dsimp only
  refine ⟨⟨1,13+48*j,by decide,by omega,by omega⟩, ?_, ?_, by omega,
    ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m,h⟩
      omega
    · rintro ⟨m,h⟩
      omega
    · rintro (⟨b,k,d,eq,book,_⟩ | ⟨b,_,_,eq,_,_⟩)
      · have even : 9*b+1 = 2*(4^k*d) := by simpa [Nat.mul_assoc] using book
        omega
      · omega
  · intro hit
    have := support32 hit
    omega
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact noPrefix24 pre (by omega)
  · intro hit
    have := CollatzResidualBase0Six84.nexo_in_phase84 hit
    omega
  · intro hit
    have := CollatzResidualBase0Six84.monks_in_phase84 hit
    omega
  · rintro ⟨k,h⟩
    omega

end CollatzResidualBase0Rank0
