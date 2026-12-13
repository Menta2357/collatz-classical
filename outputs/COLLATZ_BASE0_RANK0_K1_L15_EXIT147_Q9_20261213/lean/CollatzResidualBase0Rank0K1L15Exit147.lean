import Base0K1Exit147

namespace CollatzResidualBase0Rank0K1L15Exit147

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1Exit147 (Exit147)

local notation "AdaptiveRemoved" => CollatzResidualBase0Rank0K1L15Adaptive.Removed

def a (q : Nat) := Base0K1L15.a q

def Good (q n d t h δ : Nat) : Prop :=
  Base0K1L15.Reserve q n d t ∧ 1≤h ∧ δ%2=1 ∧
  Base0K1L15.e t+1=2^h*δ ∧ Base0K1L15.R h δ%4=1 ∧ Exit147 (Base0K1L15.b h δ)

def Removed (i : Nat) : Prop := ∃ q n d t h δ, i=a q ∧ Good q n d t h δ

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬AdaptiveRemoved i → ¬Base0K1L15Even12.Removed i → ¬Removed i → Transfer i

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
      ¬Base0K1L15Even24.Removed (a q) ∧ ¬AdaptiveRemoved (a q) ∧
      ¬Base0K1L15Even12.Removed (a q) := by
  rcases good with ⟨reserve,_,odd,entry,rphase,exit⟩
  have bphase := Base0K1Exit147.phase16 exit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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

  · rintro ⟨q',m,v,s,k,u,eq,old,_,oldOdd,oldEntry,_,paid⟩
    have qeq := original_injective eq
    subst q'
    obtain ⟨rfl,rfl⟩ := sameCut reserve old odd oldOdd entry oldEntry
    exact Base0K1Exit147.disjoint exit paid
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
      ¬Base0K1L15Even24.Removed (a q) ∧ ¬AdaptiveRemoved (a q) ∧
      ¬Base0K1L15Even12.Removed (a q) ∧ Removed (a q) := by
  have original := good
  obtain ⟨noL15,noOdds,no24,noAdaptive,no12⟩ := disjoint good
  rcases good with ⟨reserve,_,_,_,_,_⟩
  obtain ⟨three,_,entry,_,_⟩ := reserve
  have phase := Base0K1Direct17.qPhase3 entry three
  refine ⟨by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aEligible q,
    by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    Base0K1FirstCut.aNotDirect q,
    ?_, by unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a; omega,
    ?_, ?_, ?_, ?_, Base0K1L15.noDirect17 original.1,
    noL15, noOdds, no24, noAdaptive, no12, ⟨q,n,d,t,h,δ,rfl,original⟩⟩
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

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1L15Even12.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 noAdaptive no12
  by_cases hit : Removed i
  · rcases hit with ⟨q,n,d,t,h,δ,rfl,reserve,large,oddδ,entry,phase,exit⟩
    exact Base0K1Exit147.transferFamily reserve large entry oddδ phase exit
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 hit

theorem remaining_iff : CollatzResidualBase0Rank0K1L15Even12.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 noAdaptive no12 _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 noAdaptive no12,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1L15Even12.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
        ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
        ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬AdaptiveRemoved i → ¬Base0K1L15Even12.Removed i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem controlGood : Good 5427712077288249 0 15094002168057 40799823029553 1 44614606482816339 := by
  refine ⟨?_, by decide, by decide, ?_, ?_, ?_⟩
  · unfold Base0K1L15.Reserve Base0K1L15.M
    decide +kernel
  · unfold Base0K1L15.e
    decide +kernel
  · unfold Base0K1L15.R
    decide +kernel
  · have hb : Base0K1L15.b 1 44614606482816339=11153651620704084 := by
      unfold Base0K1L15.b Base0K1L15.R
      decide +kernel
    rw [hb]
    exact Exit147.last 2788412905176021 5 65353427465063
      31017349363301 (by decide) (by decide) (by decide) (by decide)

theorem fresh18758172939108191793 :
    let i := 18758172939108191793
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
      ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
      ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
      ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
      ¬AdaptiveRemoved i ∧ ¬Base0K1L15Even12.Removed i ∧ Removed i :=
  fresh controlGood

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Base0K1FirstCut.Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧ ¬Base0K1Q6.Removed 34353 ∧
      ¬Base0K1Direct17.Removed 34353 ∧ ¬Base0K1L15.Removed 34353 ∧
      ¬Base0K1L15Odds.Removed 34353 ∧ ¬Base0K1L15Even24.Removed 34353 ∧
      ¬AdaptiveRemoved 34353 ∧ ¬Base0K1L15Even12.Removed 34353 ∧ ¬Removed 34353 := by
  obtain ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,
    noDirect17,noL15,noOdds,no24,noAdaptive,no12⟩ :=
    CollatzResidualBase0Rank0K1L15Even12.pending34353
  refine ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,
    noDirect17,noL15,noOdds,no24,noAdaptive,no12,?_⟩
  rintro ⟨q,n,d,t,h,δ,eq,good⟩
  have phase := Base0K1Direct17.qPhase3 good.1.2.2.1 good.1.1
  unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

end CollatzResidualBase0Rank0K1L15Exit147
