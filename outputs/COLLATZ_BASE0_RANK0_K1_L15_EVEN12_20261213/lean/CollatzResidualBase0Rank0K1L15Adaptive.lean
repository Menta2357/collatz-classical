import Base0K1L15Even24
import Base0L15AdaptiveEven

namespace CollatzResidualBase0Rank0K1L15Adaptive

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0L15AdaptiveEven (Paid)

def a (q : Nat) := Base0K1L15.a q

def Good (q n d t h δ : Nat) : Prop :=
  Base0K1L15.Reserve q n d t ∧ 1≤h ∧ δ%2=1 ∧
  Base0K1L15.e t+1=2^h*δ ∧ Base0K1L15.R h δ%4=1 ∧ Paid (Base0K1L15.b h δ)

def Removed (i : Nat) : Prop := ∃ q n d t h δ, i=a q ∧ Good q n d t h δ

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i → ¬Removed i → Transfer i

theorem paid_phase {b : Nat} (paid : Paid b) : b%16=4 := by
  cases paid <;> omega

private theorem sameCut {q n d t h δ m v s k u : Nat}
    (reserve : Base0K1L15.Reserve q n d t) (old : Base0K1L15.Reserve q m v s)
    (odd : δ%2=1) (oldOdd : u%2=1)
    (entry : Base0K1L15.e t+1=2^h*δ) (oldEntry : Base0K1L15.e s+1=2^k*u) :
    h=k ∧ δ=u := by
  obtain ⟨_,_,sameT⟩ := Base0K1L15Odds.uniqueReserve reserve old
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  rw [sameH] at equalPow
  exact ⟨sameH, Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow⟩

private theorem original_injective {q q' : Nat} (eq : a q = a q') : q=q' := by
  unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem disjoint {q n d t h δ : Nat} (good : Good q n d t h δ) :
    ¬Base0K1L15.Removed (a q) ∧ ¬Base0K1L15Odds.Removed (a q) ∧
      ¬Base0K1L15Even24.Removed (a q) := by
  rcases good with ⟨reserve,_,odd,entry,rphase,paid⟩
  have bphase := paid_phase paid
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q',m,v,s,k,u,eq,old,_,oldOdd,oldEntry,branch⟩
    have qeq := original_injective eq
    subst q'
    obtain ⟨rfl,rfl⟩ := sameCut reserve old odd oldOdd entry oldEntry
    rcases branch with direct | ⟨_,oldB,_,_,_⟩ <;> omega
  · rintro ⟨q',m,v,s,k,u,eq,old,_,oldOdd,oldEntry,_,oldB,_,_,_,_⟩
    have qeq := original_injective eq
    subst q'
    obtain ⟨rfl,rfl⟩ := sameCut reserve old odd oldOdd entry oldEntry
    omega
  · rintro ⟨q',m,v,s,k,u,eq,old,_,oldOdd,oldEntry,_,oldB⟩
    have qeq := original_injective eq
    subst q'
    obtain ⟨rfl,rfl⟩ := sameCut reserve old odd oldOdd entry oldEntry
    omega

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
    ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧
    ¬Base0K1Q6.Removed (a q) ∧ ¬Base0K1Direct17.Removed (a q) ∧
    ¬Base0K1L15.Removed (a q) ∧ ¬Base0K1L15Odds.Removed (a q) ∧
      ¬Base0K1L15Even24.Removed (a q) ∧ Removed (a q) := by
  have original := good
  obtain ⟨noL15,noOdds,no24⟩ := disjoint good
  rcases good with ⟨reserve,_,_,_,_,_⟩
  obtain ⟨three,_,entry,_,_⟩ := reserve
  have phase := Base0K1Direct17.qPhase3 entry three
  refine ⟨by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    ?_, ?_, ?_, ?_, Base0K1L15.noDirect17 original.1,
    noL15, noOdds, no24, ⟨q,n,d,t,h,δ,rfl,original⟩⟩
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at old
    omega
  · rintro ⟨v,nonzero,eq⟩
    have same : v=q := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero three
  · rintro ⟨v,eq⟩
    have same : q=196608*v := by
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q3.q v := by
      rw [Base0K1Q3.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q3.q_phase v
    omega
  · rintro ⟨v,eq⟩
    have same : q=Base0K1Q6.q v := by
      rw [Base0K1Q6.a_old_index] at eq
      unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
      omega
    have old := Base0K1Q6.q_phase v
    omega

theorem restore (rem : Remaining0) : Base0K1L15Even24.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24
  by_cases hit : Removed i
  · rcases hit with ⟨q,n,d,t,h,δ,rfl,reserve,large,oddδ,entry,phase,paid⟩
    exact Base0L15AdaptiveEven.transferFamily reserve large entry oddδ phase paid
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 hit

theorem remaining_iff : Base0K1L15Even24.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  Base0K1L15Even24.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
        ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
        ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem controlGood : Good 631642356929337 0 1756543267065 4748022005169 1 5191962062652435 := by
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_⟩
  · unfold Base0K1L15.Reserve Base0K1L15.M
    decide +kernel
  · unfold Base0K1L15.e
    decide +kernel
  · unfold Base0K1L15.R
    decide +kernel
  · exact Paid.reverse 324497628915777 0 243373221686833 182529916265124
      (by decide) (by decide) (by decide) (by decide)
      (Paid.direct 45632479066281 0 34224359299711 (by decide) (by decide) (by decide) (by decide))

theorem fresh2182955985547791921 :
    let i := 2182955985547791921
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
      ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
      ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
      ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧ Removed i :=
  fresh controlGood

private theorem q9_not_reserve {q n d t : Nat} (eq : 34353=a q)
    (reserve : Base0K1L15.Reserve q n d t) : False := by
  have phase := Base0K1Direct17.qPhase3 reserve.2.2.1 reserve.1
  unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Base0K1FirstCut.Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧ ¬Base0K1Q6.Removed 34353 ∧
      ¬Base0K1Direct17.Removed 34353 ∧ ¬Base0K1L15.Removed 34353 ∧
      ¬Base0K1L15Odds.Removed 34353 ∧ ¬Base0K1L15Even24.Removed 34353 ∧ ¬Removed 34353 := by
  obtain ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds⟩ :=
    CollatzResidualBase0Rank0K1L15Odds.pending34353
  refine ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds,?_,?_⟩
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q9_not_reserve eq good.1
  · rintro ⟨q,n,d,t,h,δ,eq,good⟩
    exact q9_not_reserve eq good.1

end CollatzResidualBase0Rank0K1L15Adaptive
