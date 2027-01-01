import Even594HoldoutCore
namespace Even594HoldoutRows
open Even594HoldoutCore CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def rows : List Row := [⟨457640,524288,7736278531956822196479,8862938119652501095929,23,20⟩,⟨84218,131072,632749701983729156073,984770902183611232881,21,18⟩,⟨113306,1048576,2873116677675688028475,26588814358957503287787,24,21⟩,⟨635570,1048576,1790689016530465417145,2954312706550833698643,24,21⟩,⟨51994,524288,878949360805549499871,8862938119652501095929,23,20⟩,⟨222170,262144,2503817189442957512778,2954312706550833698643,22,19⟩,⟨896746,1048576,7579619698458394567467,8862938119652501095929,24,21⟩]
theorem links : rows.all Row.links=true := by decide +kernel
def Proposed (i : Nat) : Prop := ∃ e∈rows, ∃ v, e.admiss (v%64)=true ∧ i=a (173+512*e.z v)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨e,he,v,hv,rfl⟩ _ _ ih
  exact solve e v (List.all_eq_true.mp links _ he) hv ih

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨e,he,v,hv,rfl⟩
    have eq : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*e.z v)) = a (173+512*e.z v) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*e.z v))
    rw [eq] at live
    exact ⟨live.1,live.2,.inr ⟨e,he,v,hv,rfl⟩⟩
end Even594HoldoutRows
