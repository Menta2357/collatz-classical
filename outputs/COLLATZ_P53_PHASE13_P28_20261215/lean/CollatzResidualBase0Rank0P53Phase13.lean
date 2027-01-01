import Joint31

namespace CollatzResidualBase0Rank0P53Phase13
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53SevenE199.Prior i ∨ CollatzResidualBase0Rank0P53SevenE199.Added i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ i%2048=13)

theorem exterior (rem : Remaining0) : Phase13.Exterior := by
  intro i need old n13
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old n13)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53SevenE199.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases phase : i%2048=13
  · exact (Frozen31.fromExterior (exterior rem)).1 i phase
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old phase)

theorem remaining_iff : CollatzResidualBase0Rank0P53SevenE199.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53SevenE199.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ i%2048=13)) ↔
      P53Weighted.Need i ∧ ¬Prior i ∧ i%2048=13 := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh (t : Nat) :
    P53Weighted.Need (13+6144*t) ∧ ¬Prior (13+6144*t) ∧ (13+6144*t)%2048=13 :=
  Phase13.fresh t

theorem pending21 : P53Weighted.Need 21 ∧ ¬(Prior 21 ∨ 21%2048=13) := by
  obtain ⟨hn,old,phase⟩ := Phase13.pending21
  exact ⟨hn,fun h => h.elim old phase⟩

theorem p28_19_to_31 (rem : Remaining0) (k : Nat) (hk : 0<k) :
    Converges (3^19*(2^110*k-1)-1) → Converges (3^31*(2^110*k-1)-1) :=
  (Frozen31.fromExterior (exterior rem)).2 k hk
end CollatzResidualBase0Rank0P53Phase13
