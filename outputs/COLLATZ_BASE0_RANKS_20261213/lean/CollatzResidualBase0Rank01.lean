import CollatzResidualBase0Rank01Interface
import Base0Rank2Last
import Base0Rank2Phase18

namespace CollatzResidualBase0Rank01

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Rank2Partial (Outside01)
open Base0Rank2Last (transfer426mod1536 transfer810mod1536)
open CollatzResidualBase0Rank01Interface (Nonrecursive ReturnY)

private theorem phase42 (rem : Outside01) {i : Nat} (phase : i%384=42)
    (cut : (3*i+2)%8192≠0) : Transfer i := by
  have split : i%1536=42 ∨ i%1536=426 ∨ i%1536=810 ∨ i%1536=1194 := by omega
  rcases split with h | h | h | h
  · rw [show i=42+1536*(i/1536) by omega]
    exact Base0Rank2Last.transfer42 rem (i/1536)
  · rw [show i=426+1536*(i/1536) by omega]
    exact transfer426mod1536 rem (i/1536)
  · rw [show i=810+1536*(i/1536) by omega]
    exact transfer810mod1536 rem (i/1536)
  · by_cases first : i%3072=1194
    · rw [show i=1194+3072*(i/3072) by omega]
      exact Base0Rank2Last.transfer1194 rem (i/3072)
    by_cases second : i%6144=5802
    · rw [show i=5802+6144*(i/6144) by omega]
      exact Base0Rank2Last.transfer5802 rem (i/6144)
    have last : i%24576=8874 ∨ i%24576=15018 ∨ i%24576=21162 := by omega
    rcases last with h' | h' | h'
    · rw [show i=8874+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer8874 rem (i/24576)
    · rw [show i=15018+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer15018 rem (i/24576)
    · rw [show i=21162+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer21162 rem (i/24576)

private theorem phase682 (rem : Outside01) {i : Nat} (phase : i%1536=682)
    (cut : (3*i+2)%8192≠0) : Transfer i := by
  have split : i%6144=2218 ∨ i%6144=3754 ∨ i%6144=5290 ∨ i%6144=682 := by omega
  rcases split with h | h | h | h
  · rw [show i=2218+6144*(i/6144) by omega]
    exact Base0Rank2Last.transfer2218 rem (i/6144)
  · rw [show i=3754+6144*(i/6144) by omega]
    exact Base0Rank2Last.transfer3754 rem (i/6144)
  · rw [show i=5290+6144*(i/6144) by omega]
    exact Base0Rank2Last.transfer5290 rem (i/6144)
  · have last : i%24576=682 ∨ i%24576=6826 ∨ i%24576=12970 := by omega
    rcases last with h' | h' | h'
    · rw [show i=682+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer682 rem (i/24576)
    · rw [show i=6826+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer6826 rem (i/24576)
    · rw [show i=12970+24576*(i/24576) by omega]
      exact Base0Rank2Last.transfer12970 rem (i/24576)

theorem nonrecursive (rem : Outside01) : Nonrecursive := by
  intro i rank ternary cut
  have phases : i%96=10 ∨ i%96=18 ∨ i%96=34 ∨ i%96=42 ∨ i%96=58 ∨
      i%96=66 ∨ i%96=82 ∨ i%96=90 := by omega
  rcases phases with h | h | h | h | h | h | h | h
  · by_cases tail : i%1536=682
    · exact phase682 rem tail cut
    · exact Base0Rank2Extension.transfer10OfPhase rem i h tail
  · rw [show i=18+96*(i/96) by omega]
    exact Base0Rank2Phase18.fromPrior rem (Base0Rank2Extension.transfer34mod96 rem)
      (Base0Rank2Extension.transfer298mod768 rem) (i/96)
  · rw [show i=34+96*(i/96) by omega]
    exact Base0Rank2Extension.transfer34mod96 rem (i/96)
  · by_cases tail : i%384=42
    · exact phase42 rem tail cut
    · exact Base0Rank2Extension.transfer42OfPhase rem i h tail
  · rw [show i=58+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer58mod96 rem (i/96)
  · rw [show i=66+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer66 rem (i/96)
  · rw [show i=82+96*(i/96) by omega]
    exact Base0Rank2Partial.transfer82mod96 rem (i/96)
  · rw [show i=90+96*(i/96) by omega]
    exact Base0Rank2Extension.transfer90mod96 rem (i/96)

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Base0Rank2Partial.Outside01 :=
  CollatzResidualBase0Rank01Interface.conditional_equivalence
    nonrecursive Base0Rank2Last.return42 Base0Rank2Last.return298

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → i%4≠2 → Transfer i) :=
  convergence_iff_remaining

def Rank01 (i : Nat) : Prop :=
  ∃ j d : Nat, j≤1 ∧ d%2=1 ∧ i+2=2^j*d

theorem rank_iff_guard (i : Nat) :
    Rank01 i ↔ LowRank i ∧ i%8≠6 ∧ i%4≠2 := by
  constructor
  · rintro ⟨j,d,small,odd,book⟩
    refine ⟨⟨j,d,by omega,odd,book⟩, ?_, ?_⟩
    all_goals
      have phases : j=0 ∨ j=1 := by omega
      rcases phases with rfl | rfl <;> simp only [Nat.reducePow] at book <;> omega
  · rintro ⟨low,noHigh,noTwo⟩
    obtain ⟨j,d,small,odd,book⟩ := (CollatzResidualBase0Rank02.rank_iff i low).mp noHigh
    refine ⟨j,d,?_,odd,book⟩
    by_cases two : j=2
    · subst j
      simp only [Nat.reducePow] at book
      omega
    · omega

theorem convergence_iff_ranks :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, Rank01 i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → Transfer i) := by
  apply convergence_iff_remaining.trans
  constructor
  · intro rem i rank eligible outside no15 noDirect noNexo noMonks noSix no84 no6
    obtain ⟨low,noHigh,noTwo⟩ := (rank_iff_guard i).mp rank
    exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigh noTwo
  · intro rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 noHigh noTwo
    exact rem i ((rank_iff_guard i).mpr ⟨low,noHigh,noTwo⟩)
      eligible outside no15 noDirect noNexo noMonks noSix no84 no6

end CollatzResidualBase0Rank01
