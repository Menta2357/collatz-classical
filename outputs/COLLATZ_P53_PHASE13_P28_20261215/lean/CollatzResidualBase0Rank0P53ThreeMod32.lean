import P53M32Witness

namespace CollatzResidualBase0Rank0P53ThreeMod32
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0A1563P28Q37 (Old Added)
open P53Block1365 (Block)

def Prior (i : Nat) : Prop := Block i ∨ (Old i ∨ Added i)
def Remaining0 : Prop := Outside (fun i => Prior i ∨ i % 32 = 3)

theorem restrictM32 (rem : Remaining0) : P53M32.Outside := by
  intro i hv
  obtain ⟨⟨⟨adm,noOld⟩,noBlock⟩,_⟩ := hv.1
  obtain ⟨p,nf,n443,n205,n343,n38⟩ := adm
  exact rem i p nf n443 n205 n343 n38
    (fun h => h.elim (fun old => old.elim noBlock noOld) hv.2)

theorem remaining_iff : CollatzResidualBase0Rank0P53Block1365.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h),
    fun rem => P53Three.restore (P53M32.restore (restrictM32 rem))⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Block1365.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ (Prior i ∨ i % 32 = 3)) ↔
      P53Weighted.Need i ∧ i % 32 = 3 := by
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,h.resolve_left (fun old => old.elim hn.2 hn.1.2)⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,Or.inr h⟩

theorem fresh3 : P53Weighted.Need 3 ∧ 3 % 32 = 3 :=
  ⟨P53M32.fresh3.1.1, by decide⟩

theorem fresh99 (t : Nat) :
    P53Weighted.Need (99+55296*t) ∧ (99+55296*t)%32=3 :=
  ⟨(P53M32.fresh99 t).1.1, by omega⟩

end CollatzResidualBase0Rank0P53ThreeMod32
