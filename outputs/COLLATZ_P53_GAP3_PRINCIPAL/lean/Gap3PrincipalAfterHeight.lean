import NexoGap3PrincipalHPBridge232
import R370Y58HeightActive
import R370Y58Activation
namespace Gap3PrincipalAfterHeight
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
abbrev Prior := R370Y58HeightActive.Updated
abbrev Support := NexoPhase1021Gap3PrincipalProjection.Support
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Prior i
def Updated (i : Nat) := Prior i ∨ Added i
def Remaining := Rest Updated
theorem disjoint (i : Nat) (s : Support i) : ¬R370Y58HeightActive.Cut i := by
  obtain ⟨v,a,z,t,eq,_,_⟩ := s
  rintro ⟨h,r,_,_,eq'⟩
  simp only [NexoPhase1021Gap15Direct.O, Prog.at] at eq
  simp only [R370Y58Height.a, Prog.at] at eq'
  have L : i % 262144 = 29693 := by omega
  have R : i % 262144 = 261117 := by omega
  omega
theorem restore (rem : Remaining) : R370Y58HeightActive.Remaining := by
  intro i live outside
  by_cases hit : Added i
  · exact NexoPhase1021Gap3PrincipalProjection.whole i hit.1
  · exact rem i live (fun h => h.elim outside hit)
theorem remaining_iff : R370Y58HeightActive.Remaining ↔ Remaining :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)), restore⟩
theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining :=
  ((R370Y58Activation.convergence_iff_remaining.trans R370Y58232Active.remaining_iff).trans
    R370Y58HeightActive.remaining_iff).trans remaining_iff
theorem exact_delta (i : Nat) : (LiveNow i ∧ ¬Prior i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,out,old|hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩
theorem witness : Added 80207705085 := by
  have H := NexoGap3PrincipalHPBridge232.witness
  refine ⟨H.1,H.2.1,?_⟩
  intro hit
  rcases hit with old | height
  · exact H.2.2 old
  · exact disjoint _ H.1 height
end Gap3PrincipalAfterHeight
