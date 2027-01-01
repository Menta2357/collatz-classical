import CollatzResidualBase0Rank0K1L15Adaptive
import Base0K1L15Even12

namespace CollatzResidualBase0Rank0K1L15Even12

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0K1L15Even12 (Good Removed a)

local notation "AdaptiveRemoved" => CollatzResidualBase0Rank0K1L15Adaptive.Removed

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬AdaptiveRemoved i → ¬Removed i → Transfer i

theorem restoreEven12 (rem : Remaining0) : Base0K1L15Even12.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 no12
  by_cases adaptive : AdaptiveRemoved i
  · rcases adaptive with ⟨q,n,d,t,h,δ,rfl,reserve,large,oddδ,entry,phase,paid⟩
    exact Base0L15AdaptiveEven.transferFamily reserve large entry oddδ phase paid
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 adaptive no12

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1L15Adaptive.Remaining0 := by
  have old := Base0K1L15Even12.restore (restoreEven12 rem)
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 _
  exact old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24

theorem remaining_iff : CollatzResidualBase0Rank0K1L15Adaptive.Remaining0 ↔ Remaining0 :=
  ⟨fun old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 noAdaptive _ =>
    old i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6 noDirect17 noL15 noOdds no24 noAdaptive,
    restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0K1L15Adaptive.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
        ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
        ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
        ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
        ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
        ¬AdaptiveRemoved i → ¬Removed i → Transfer i) :=
  convergence_iff_remaining

theorem disjoint {i : Nat} (hit : Removed i) : ¬AdaptiveRemoved i := by
  rcases hit with ⟨q,n,d,t,h,δ,rfl,reserve,_,odd,entry,_,even12⟩
  rintro ⟨q',m,v,s,k,u,eq,old,_,oldOdd,oldEntry,_,paid⟩
  have qeq : q=q' := by
    unfold CollatzResidualBase0Rank0K1L15Adaptive.a Base0K1L15.a
      Base0K1Direct17.a Base0K1FirstCut.a at eq
    omega
  subst q'
  obtain ⟨_,_,sameT⟩ := Base0K1L15Odds.uniqueReserve reserve old
  have equalPow : 2^h*δ=2^k*u := by
    calc
      2^h*δ = Base0K1L15.e t+1 := entry.symm
      _ = Base0K1L15.e s+1 := by rw [sameT]
      _ = 2^k*u := oldEntry
  have sameH := Base0K1L15.uniqueOddPow h k δ u odd oldOdd equalPow
  rw [sameH] at equalPow
  have sameDelta : δ=u := Nat.mul_left_cancel (Nat.pow_pos (by decide)) equalPow
  have bphase := CollatzResidualBase0Rank0K1L15Adaptive.paid_phase paid
  rw [sameH,sameDelta] at even12
  omega

theorem fresh {q n d t h δ : Nat} (good : Good q n d t h δ) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧ ¬Base0Direct27.Direct (a q) ∧
      ¬Excluded (a q) ∧ a q%128≠103 ∧ ¬Base0K1FirstCut.Retired (a q) ∧
      ¬Base0K1Q0.Removed (a q) ∧ ¬Base0K1Q3.Removed (a q) ∧ ¬Base0K1Q6.Removed (a q) ∧
      ¬Base0K1Direct17.Removed (a q) ∧ ¬Base0K1L15.Removed (a q) ∧
      ¬Base0K1L15Odds.Removed (a q) ∧ ¬Base0K1L15Even24.Removed (a q) ∧
      ¬AdaptiveRemoved (a q) ∧ Removed (a q) := by
  obtain ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds,no24,hit⟩ :=
    Base0K1L15Even12.fresh good
  exact ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds,
    no24,disjoint hit,hit⟩

theorem fresh28405776316075569 :
    let i := 28405776316075569
    i%2=1 ∧ Eligible0 i ∧ i%32≠15 ∧ ¬Base0Direct27.Direct i ∧
      ¬Excluded i ∧ i%128≠103 ∧ ¬Base0K1FirstCut.Retired i ∧
      ¬Base0K1Q0.Removed i ∧ ¬Base0K1Q3.Removed i ∧ ¬Base0K1Q6.Removed i ∧
      ¬Base0K1Direct17.Removed i ∧ ¬Base0K1L15.Removed i ∧
      ¬Base0K1L15Odds.Removed i ∧ ¬Base0K1L15Even24.Removed i ∧
      ¬AdaptiveRemoved i ∧ Removed i :=
  fresh Base0K1L15Even12.controlGood

theorem pending34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧ ¬Base0Direct27.Direct 34353 ∧
      ¬Excluded 34353 ∧ 34353%128≠103 ∧ ¬Base0K1FirstCut.Retired 34353 ∧
      ¬Base0K1Q0.Removed 34353 ∧ ¬Base0K1Q3.Removed 34353 ∧ ¬Base0K1Q6.Removed 34353 ∧
      ¬Base0K1Direct17.Removed 34353 ∧ ¬Base0K1L15.Removed 34353 ∧
      ¬Base0K1L15Odds.Removed 34353 ∧ ¬Base0K1L15Even24.Removed 34353 ∧
      ¬AdaptiveRemoved 34353 ∧ ¬Removed 34353 := by
  obtain ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds,no24,noAdaptive⟩ :=
    CollatzResidualBase0Rank0K1L15Adaptive.pending34353
  refine ⟨odd,eligible,no15,noDirect,no45,no103,noOld,noQ0,noQ3,noQ6,noDirect17,noL15,noOdds,no24,noAdaptive,?_⟩
  rintro ⟨q,n,d,t,h,δ,eq,good⟩
  have phase := Base0K1Direct17.qPhase3 good.1.2.2.1 good.1.1
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

end CollatzResidualBase0Rank0K1L15Even12
