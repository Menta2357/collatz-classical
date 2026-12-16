import P53Scope322

namespace CollatzResidualBase0Rank0P53Phase1_27_31
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open P53Local322 (Target Live)

def Prior (i : Nat) : Prop := CollatzResidualBase0Rank0P53Phase21_25.Prior i ∨ CollatzResidualBase0Rank0P53Phase21_25.Added i
def Remaining0 : Prop := Outside (fun i => Prior i ∨ Target i)

theorem exterior (rem : Remaining0) : P53Local322.Exterior := by
  intro i need old nt
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,_⟩,_⟩ := need
  exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old nt)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53Phase21_25.Remaining0 := by
  intro i p nf n443 n205 n343 n38 old
  by_cases target : Target i
  · have noPrior (h : CollatzResidualBase0Rank0P53ThreeMod32.Prior i) : False := by
      apply old
      repeat' first | exact h | apply Or.inl
    have need : P53Weighted.Need i :=
      ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,fun h => noPrior (Or.inr h)⟩,
        fun h => noPrior (Or.inl h)⟩
    exact P53Local322.fromPointwise (exterior rem) i need target
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim old target)

theorem remaining_iff : CollatzResidualBase0Rank0P53Phase21_25.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53Phase21_25.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Prior i ∧ (Prior i ∨ Target i)) ↔ Live i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,h.resolve_left old⟩
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,old,Or.inr h⟩

theorem fresh (t : Nat) : Live (1+110592*t) ∧ Live (27+110592*t) ∧ Live (31+110592*t) :=
  ⟨P53Local322.live1 t,P53Local322.live27 t,P53Local322.live31 t⟩

end CollatzResidualBase0Rank0P53Phase1_27_31
