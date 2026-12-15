import P53N17Live
import P53WideSelector
import CollatzResidualBase0Rank0P53ThreeMod32

namespace CollatzResidualBase0Rank0P53N17N81
open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0Rank0A111431 (Outside)
open CollatzResidualBase0Rank0P53ThreeMod32 (Prior)
open P53Three (U rank IH)
open P53Flex (a)

def Family (i : Nat) : Prop := ∃ s, i = a (17+64*s)
def Previous (i : Nat) : Prop := Prior i ∨ i%32=3
def Remaining0 : Prop := Outside (fun i => Previous i ∨ Family i)

theorem support {i : Nat} (h : Family i) : i%2048=341 := by
  obtain ⟨s,rfl⟩ := h
  unfold a
  omega

theorem payExterior (rem : Remaining0) (i : Nat) (need : P53Weighted.Need i)
    (phase : i%32≠3) (nfam : ¬Family i) : Transfer i := by
  obtain ⟨⟨⟨p,nf,n443,n205,n343,n38⟩,noOld⟩,noBlock⟩ := need
  exact rem i p nf n443 n205 n343 n38
    (fun h => h.elim (fun old => old.elim (fun prior => prior.elim noBlock noOld) phase) nfam)

theorem leaves (rem : Remaining0) : P53M32.Leaves := by
  intro i hv spare
  exact payExterior rem i hv.1.1 hv.2 (fun h => spare.2.2 (support h))

theorem restoreU (rem : Remaining0) : P53Three.Remaining0 := by
  intro i
  induction i using (measure rank).wf.induction with
  | h i smaller =>
    intro hu
    by_cases phase : i%32=3
    · exact P53M32.transferFamily (leaves rem) i phase (P53M32.ternary hu)
    by_cases fam : Family i
    · obtain ⟨s,rfl⟩ := fam
      have ih : IH (a (17+64*s)) := fun j uj down => smaller j (P53Three.lower down) uj
      by_cases even : s%2=0
      · have eq : 17+64*s=17+128*(s/2) := by omega
        rw [eq] at ih ⊢
        exact P53N17.n17mod128 _ ih
      · have eq : 17+64*s=81+128*(s/2) := by omega
        rw [eq] at hu ih ⊢
        exact P53Wide.n81mod128 _ hu ih
    · exact payExterior rem i hu.1 phase fam

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0P53ThreeMod32.Remaining0 :=
  A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h) (P53Three.restore (restoreU rem))

theorem remaining_iff : CollatzResidualBase0Rank0P53ThreeMod32.Remaining0 ↔ Remaining0 :=
  ⟨A11OrderedRestoration.restrictOutside (fun _ h => Or.inl h), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0P53ThreeMod32.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (P53Weighted.Need i ∧ i%32≠3 ∧ (Previous i ∨ Family i)) ↔
      P53Weighted.Need i ∧ i%32≠3 ∧ Family i := by
  constructor
  · rintro ⟨hn,np,h⟩
    exact ⟨hn,np,h.resolve_left (fun h => h.elim (fun h => h.elim hn.2 hn.1.2) np)⟩
  · rintro ⟨hn,np,h⟩
    exact ⟨hn,np,Or.inr h⟩

theorem fresh (t : Nat) :
    P53Weighted.Need (a (17+128*(4+27648*t))) ∧
    (a (17+128*(4+27648*t)))%32≠3 ∧ Family (a (17+128*(4+27648*t))) := by
  obtain ⟨hu,np,_⟩ := P53N17.live4 t
  exact ⟨hu.1,np,⟨2*(4+27648*t),by congr 1 <;> omega⟩⟩

theorem pending7 : P53Weighted.Need 7 ∧ 7%32≠3 ∧ ¬Family 7 := by
  exact ⟨P53M32.retained7.1.1,P53M32.retained7.2,
    fun h => (by decide : (7 : Nat)%2048≠341) (support h)⟩
end CollatzResidualBase0Rank0P53N17N81
