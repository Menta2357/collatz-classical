import A1563Cut47

namespace CollatzResidualBase0Rank0A1563Cut47

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open A11OrderedRestoration (Admitted JointHit Row1917 Row1387 Rows)
open A797Prelude (Phase797)
open A1563Clock (Live Hit Reduced)
open A1563Cut47 (Row)

def Remaining0 : Prop := A1563Cut47.Remaining47

theorem clock_iff : Reduced ↔ Remaining0 :=
  A1563Cut47.remaining_iff

theorem remaining_iff : CollatzResidualBase0Rank0A11797.Remaining0 ↔ Remaining0 :=
  A1563Cut47.parent_iff

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  A1563Cut47.convergence_iff_remaining

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      CollatzResidualBase0Rank0A111431.Outside
        (fun i => (JointHit i ∨ Phase797 i) ∨ (Hit i ∨ Row i)) :=
  convergence_iff_remaining

theorem disjoint {i : Nat} (row : Row i) : ¬Hit i :=
  A1563Cut47.disjoint row

theorem fresh89 : Live (A1563Clock.a89 0) ∧ ¬Hit (A1563Clock.a89 0) ∧ Row (A1563Clock.a89 0) :=
  A1563Cut47.fresh

theorem pending3 : Live 3 ∧ ¬Hit 3 ∧ ¬Row 3 := by
  have eligible : Eligible0 3 := by
    refine ⟨by decide, by decide, ?_⟩
    rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;> omega
  have direct : ¬Base0Direct27.Direct 3 := by
    generalize eq : 3 = i
    rintro ⟨_,_,_,_,p,_,_,_⟩
    cases p <;> omega
  have no58 : ¬Base0Corte58Q12.Removed58 3 := by
    intro h
    have := Base0Corte58Q12.removed58Phase h
    omega
  have prior := A7971387.priorNo54 3 (by decide) eligible (by decide) direct
    (by decide) (by decide) (by decide) no58
  have noFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed 3 := by
    generalize eq : 3 = i
    rintro ⟨_,_,s,h,u,bank,_,_,_⟩
    cases bank <;> unfold A11Favorable.a at eq <;> omega
  have old : ¬JointHit 3 := by
    rintro (h | (h | h))
    · have := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold Row1917 at h
      omega
    · unfold Row1387 at h
      omega
  exact ⟨⟨⟨prior,noFav,by decide,by decide,by decide,
      fun h => (by decide : (3:Nat)%2048≠1563) (A1563R38.support h)⟩,
      old, by unfold Phase797; decide⟩,
    fun h => (by decide : (3:Nat)%2048≠1563) (A1563Clock.support h),
    fun h => (by decide : (3:Nat)%2048≠1563) (A1563Cut47.support h)⟩

end CollatzResidualBase0Rank0A1563Cut47
