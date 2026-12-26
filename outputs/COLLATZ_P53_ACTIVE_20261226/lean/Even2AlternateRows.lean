import Even2AlternateCore
namespace Even2AlternateRows
open Even2AlternateCore CentralBridge CollatzCharacterBridge.CoberturaInverted
open J22EarlyOddSource (a)
def rows : List Row := [⟨121594,131072,913563279559524546699,984770902183611232881,21,18,true⟩,⟨66810,131072,501959816537468289206,984770902183611232881,21,18,false⟩,⟨159706,262144,1799859864835141670523,2954312706550833698643,22,19,true⟩]
theorem links : rows.all Row.links=true := by decide +kernel
def Proposed (i : Nat) : Prop := ∃ e∈rows, ∃ v, e.admiss (v%e.period)=true ∧ i=a (173+512*e.z v)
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
end Even2AlternateRows
