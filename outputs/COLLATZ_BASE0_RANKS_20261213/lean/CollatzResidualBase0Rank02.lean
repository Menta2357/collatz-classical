import Base0RankStage1
import Base0RankStage2

namespace CollatzResidualBase0Rank02

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32)
open CollatzResidualBase0Inversion95 (Nexo Monks)

def Remaining0 : Prop := Base0RankStage1.Outside

theorem restore (rem : Remaining0) : CollatzResidualBase0Full70.Remaining0 := by
  have phase14 : ∀ i, Eligible0 i → i%32=14 → Transfer i :=
    Base0RankStage1.restore14 rem
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6
  by_cases cut : i%8=6
  · have phases : i%32=14 ∨ i%32=30 ∨ i%32=22 := by omega
    rcases phases with h | h | h
    · exact phase14 i eligible h
    · exact Base0RankStage1.restore30 rem i eligible h
    · exact Base0RankStage2.restore22 rem phase14 i eligible h
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 cut

theorem remaining_iff : CollatzResidualBase0Full70.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 _
    exact old i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6
  · exact restore

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Full70.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → i%8≠6 → Transfer i) :=
  convergence_iff_remaining

theorem phase_iff_not_dvd (i : Nat) : i%8≠6 ↔ ¬8 ∣ (i+2) := by
  constructor
  · rintro cut ⟨k,h⟩
    omega
  · intro noDiv phase
    exact noDiv ⟨(i+2)/8, by omega⟩

def Rank02 (i : Nat) : Prop :=
  ∃ j d : Nat, j≤2 ∧ d%2=1 ∧ i+2=2^j*d

theorem rank_iff_guard (i : Nat) : Rank02 i ↔ LowRank i ∧ i%8≠6 := by
  constructor
  · rintro ⟨j,d,small,odd,book⟩
    refine ⟨⟨j,d,by omega,odd,book⟩, ?_⟩
    apply (phase_iff_not_dvd i).mpr
    rintro ⟨k,h⟩
    have choices : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases choices with rfl | rfl | rfl <;> simp only [Nat.reducePow] at book <;> omega
  · rintro ⟨⟨j,d,_,odd,book⟩,cut⟩
    refine ⟨j,d,?_,odd,book⟩
    by_cases small : j≤2
    · exact small
    exfalso
    have ej : j=3+(j-3) := by omega
    have divisible : 8 ∣ (i+2) := by
      refine ⟨2^(j-3)*d, ?_⟩
      calc
        i+2 = 2^j*d := book
        _ = 2^(3+(j-3))*d := congrArg (fun e : Nat => 2^e*d) ej
        _ = 8*(2^(j-3)*d) := by rw [Nat.pow_add, Nat.mul_assoc]
    exact (phase_iff_not_dvd i).mp cut divisible

theorem rank_iff (i : Nat) (low : LowRank i) : i%8≠6 ↔ Rank02 i :=
  ⟨fun cut => (rank_iff_guard i).mpr ⟨low,cut⟩,
    fun rank => ((rank_iff_guard i).mp rank).2⟩

theorem convergence_iff_ranks :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, Rank02 i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → Transfer i) := by
  apply convergence_iff_remaining.trans
  constructor
  · intro rem i rank eligible outside no15 noDirect noNexo noMonks noSix no84 no6
    obtain ⟨low,cut⟩ := (rank_iff_guard i).mp rank
    exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 cut
  · intro rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 no6 cut
    exact rem i ((rank_iff i low).mp cut) eligible outside no15 noDirect noNexo noMonks
      noSix no84 no6

private theorem noPrefix22 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%32=22) : False := by
  cases pre <;> omega

theorem fresh22 :
    LowRank 22 ∧ Eligible0 22 ∧ ¬Removed 22 ∧ 22%32≠15 ∧
      ¬Base0Direct27.Direct 22 ∧ ¬Nexo 22 ∧ ¬Monks 22 ∧
      (¬∃ j, 22=6+96*j) ∧ 22%128≠84 ∧ 22%32≠6 ∧ ¬Rank02 22 := by
  refine ⟨⟨3,3,by decide,by decide,by decide⟩, ?_, ?_, by decide, ?_, ?_, ?_,
    ?_, by decide, by decide, ?_⟩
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
    exact noPrefix22 pre (by decide)
  · intro hit
    have := CollatzResidualBase0Six84.nexo_in_phase84 hit
    omega
  · intro hit
    have := CollatzResidualBase0Six84.monks_in_phase84 hit
    omega
  · rintro ⟨j,h⟩
    omega
  · intro rank
    exact ((rank_iff_guard 22).mp rank).2 (by decide)

end CollatzResidualBase0Rank02
