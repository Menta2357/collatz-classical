import P53N1Selector
import CollatzResidualBase0Rank0P53N17N81

namespace CollatzResidualBase0Rank0P53N1
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0P53ThreeMod32 (Prior)
open CollatzResidualBase0Rank0P53N17N81 (Previous)
open P53Flex (a)

def Family (i : Nat) : Prop := ∃ r, i = a (1+128*r)
def Old (i : Nat) : Prop := Previous i ∨ CollatzResidualBase0Rank0P53N17N81.Family i
def Remaining0 : Prop := Outside (fun i => Old i ∨ Family i)

theorem support {i : Nat} (h : Family i) : i%2048=341 := by
  obtain ⟨r,rfl⟩ := h
  exact P53Flex.phase341 _

theorem separate {i : Nat} (h : Family i) :
    ¬CollatzResidualBase0Rank0P53N17N81.Family i ∧ i%32≠3 := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨fun ⟨s,e⟩ => (P53N1.separate r s).1 e, (P53N1.separate r 0).2⟩

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53N17N81.Remaining0 := by
  intro i p nf n443 n205 n343 n38 notOld
  by_cases fam : Family i
  · obtain ⟨r,rfl⟩ := fam
    apply P53N1.n1restricted
    intro j hu no3 no341 _down
    obtain ⟨⟨⟨jp,jnf,j443,j205,j343,j38⟩,noPrior⟩,noBlock⟩ := hu.1
    exact rem j jp jnf j443 j205 j343 j38 (by
      rintro (((old | phase) | prev) | n1)
      · exact old.elim noBlock noPrior
      · exact no3 phase
      · exact no341 (CollatzResidualBase0Rank0P53N17N81.support prev)
      · exact no341 (support n1))
  · exact rem i p nf n443 n205 n343 n38 (fun h => h.elim notOld fam)

theorem remaining_iff : CollatzResidualBase0Rank0P53N17N81.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53N17N81.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ ¬Old i ∧ (Old i ∨ Family i)) ↔ P53Weighted.Need i ∧ Family i := by
  constructor
  · rintro ⟨hn,old,h⟩
    exact ⟨hn,h.resolve_left old⟩
  · rintro ⟨hn,h⟩
    obtain ⟨np,n3⟩ := separate h
    exact ⟨hn,fun old => old.elim (fun prev => prev.elim
      (fun prior => prior.elim hn.2 hn.1.2) n3) np,Or.inr h⟩

theorem fresh (t : Nat) :
    P53Weighted.Need (a (1+128*(13824*t))) ∧ Family (a (1+128*(13824*t))) :=
  ⟨(P53N1.live0 t).1.1, ⟨_,rfl⟩⟩

theorem pending7 : P53Weighted.Need 7 ∧ ¬(Old 7 ∨ Family 7) := by
  obtain ⟨hn,n3,np⟩ := CollatzResidualBase0Rank0P53N17N81.pending7
  exact ⟨hn,fun h => h.elim
    (fun old => old.elim (fun prev => prev.elim (fun prior => prior.elim hn.2 hn.1.2) n3) np)
    (fun fam => (by decide : (7 : Nat)%2048≠341) (support fam))⟩
end CollatzResidualBase0Rank0P53N1
