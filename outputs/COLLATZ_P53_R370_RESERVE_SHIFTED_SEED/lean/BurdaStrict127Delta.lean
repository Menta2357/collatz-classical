import Nine1175HighDelta
import StrictRestore523
import ShadowBurdaRational13StrictNetV2

namespace BurdaStrict127Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def Added (i : Nat) := ShadowBurdaRational13StrictNetV2.Guard i ∧ ¬ShadowBurdaRational13NetV2.Guard i ∧ ¬ShadowBurdaRational13CheapNet.Guard i
def Updated (i : Nat) := Nine1175HighDelta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated

theorem fresh (i : Nat) (g : Added i) :
    LiveNow i ∧ ¬Nine1175HighDelta.Updated i := by
  obtain ⟨live, old, p1037, p1663, p471, p1175, offBank, offOdd, offEven, noLow, _⟩ := ShadowBurdaRational13StrictNetV2.net i g.1
  have off (u : Nat) (eq : i = Forward1175ThreeDelta.a u) : False :=
    p1175 (by rw [eq]; exact Forward1175ThreeDelta.phase u)
  refine ⟨live, ?_⟩
  rintro ((((((((((((((((((((((((h | original1037) | original471) | dyadic) | complement) | wide471) |
      three) | neighbor) | t24) | v146) | point) | v80) | selector) | bank) | adaptive) | minus) | adjacent) | inverseNine) | even) | h8) | rational) | historical) | cheap) | low) | high)
  · exact old h
  · obtain ⟨t, rfl⟩ := original1037
    exact p1037 (by omega)
  · obtain ⟨t, rfl⟩ := original471
    exact p471 (by unfold Forward471Delta.a; omega)
  · rcases dyadic with ⟨v, _, _, rfl⟩ | ⟨v, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · rcases complement with ⟨v, _, _, rfl⟩ | ⟨v, _, _, rfl⟩
    · exact p1037 (by omega)
    · exact p1663 (by omega)
  · obtain ⟨v, _, _, _, rfl⟩ := wide471
    exact p471 (by unfold ForwardDyadic471Delta.a; omega)
  · obtain ⟨u, _, eq⟩ := three
    exact off u eq
  · obtain ⟨u, _, eq⟩ := neighbor
    exact off u eq
  · obtain ⟨t, _, eq⟩ := t24
    exact off _ eq
  · obtain ⟨v, _, eq⟩ := v146
    exact off _ eq
  · exact off 19 point
  · obtain ⟨v, _, eq⟩ := v80
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := selector
    exact off _ eq
  · exact offBank bank
  · obtain ⟨w, _, eq⟩ := adaptive
    exact off _ eq
  · obtain ⟨w, _, _, eq⟩ := minus
    exact off _ eq
  · exact offOdd adjacent
  · obtain ⟨k, _, _, eq⟩ := inverseNine
    exact off _ eq
  · exact offEven even
  · obtain ⟨t, eq⟩ := h8
    exact off _ eq

  · exact g.2.1 rational
  · obtain ⟨h3,h54,e,em,t,q,u,z,r,hq,E,R⟩ := historical.1
    exact g.2.2 ⟨h3,h54,e,em,t,q,u,z,r,by omega,E,R⟩
  · exact g.2.2 cheap.1
  · exact noLow low.1
  · obtain ⟨k, _, _, _, _, _, eq⟩ := high
    exact off _ eq

theorem paid (i : Nat) (hit : Added i) (get : ShadowBurdaRational13Strict.StrictGet i) : Transfer i :=
  (ShadowBurdaRational13StrictNetV2.net i hit.1).2.2.2.2.2.2.2.2.2.2 get

private def Extension (i : Nat) : Prop :=
  LastEvenDelta.Added i ∨
  NexoR7Delta.Added i ∨
  RepairDelta.Added i ∨
  CompressionDelta.Added i ∨
  Forward1037Delta.Added i ∨
  Forward471Delta.Added i ∨
  ForwardDyadicDelta.Added i ∨
  ForwardDyadicComplementDelta.Added i ∨
  ForwardDyadic471Delta.Added i ∨
  Forward1175ThreeDelta.Added i ∨
  Forward1175NeighborDelta.Added i ∨
  Forward1175T24Delta.Added i ∨
  Forward1175V146Delta.Added i ∨
  Forward1175PointDelta.Added i ∨
  Forward1175V80Delta.Added i ∨
  Forward1175DifferenceFourSelectorDelta.Added i ∨
  BurdaThreeDelta.Added i ∨
  Forward1175DifferenceFourAdaptiveDelta.Added i ∨
  Forward1175DifferenceFourMinusDelta.Added i ∨
  BurdaAdjacentDelta.Added i ∨
  Forward1175InverseNineDelta.Added i ∨
  BurdaAdjacentEvenDelta.Added i ∨
  Nine1175H8Delta.Added i ∨
  BurdaRational13Delta.Added i ∨ BurdaHistorical13Delta.Added i ∨ BurdaCheap13Delta.Added i ∨ BurdaLow13Delta.Added i ∨ Nine1175HighDelta.Added i ∨ Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, Extension, or_assoc,
    LastEvenDelta.Updated,
    NexoR7Delta.Updated,
    RepairDelta.Updated,
    CompressionDelta.Updated,
    Forward1037Delta.Updated,
    Forward471Delta.Updated,
    ForwardDyadicDelta.Updated,
    ForwardDyadicComplementDelta.Updated,
    ForwardDyadic471Delta.Updated,
    Forward1175ThreeDelta.Updated,
    Forward1175NeighborDelta.Updated,
    Forward1175T24Delta.Updated,
    Forward1175V146Delta.Updated,
    Forward1175PointDelta.Updated,
    Forward1175V80Delta.Updated,
    Forward1175DifferenceFourSelectorDelta.Updated,
    BurdaThreeDelta.Updated,
    Forward1175DifferenceFourAdaptiveDelta.Updated,
    Forward1175DifferenceFourMinusDelta.Updated,
    BurdaAdjacentDelta.Updated,
    Forward1175InverseNineDelta.Updated,
    BurdaAdjacentEvenDelta.Updated,
    Nine1175H8Delta.Updated,
    BurdaRational13Delta.Updated, BurdaHistorical13Delta.Updated, BurdaCheap13Delta.Updated, BurdaLow13Delta.Updated, Nine1175HighDelta.Updated]

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply StrictRestore523.restoreWith Extension
  · intro i hit get
    rcases hit with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | historical | cheap | low | high | new
    · exact LastEvenDelta.paid i a0 (ShadowBurdaRational13Strict.oldGet i get)
    · exact NexoR7Delta.paid i a1 (ShadowBurdaRational13Strict.oldGet i get)
    · exact RepairDelta.paid i a2 (ShadowBurdaRational13Strict.oldGet i get)
    · exact CompressionDelta.paid i a3 (ShadowBurdaRational13Strict.oldGet i get)
    · obtain ⟨t,rfl⟩ := a4
      exact (Forward1037Delta.net t).2.2
    · exact Forward471Delta.paid i a5 (ShadowBurdaRational13Strict.oldGet i get)
    · exact ForwardDyadicDelta.paid i a6
    · exact ForwardDyadicComplementDelta.paid i a7
    · exact ForwardDyadic471Delta.paid i a8 (ShadowBurdaRational13Strict.oldGet i get)
    · exact Forward1175ThreeDelta.paid i a9
    · exact Forward1175NeighborDelta.paid i a10
    · exact Forward1175T24Delta.paid i a11
    · exact Forward1175V146Delta.paid i a12
    · exact Forward1175PointDelta.paid i a13
    · exact Forward1175V80Delta.paid i a14
    · exact Forward1175DifferenceFourSelectorDelta.paid i a15
    · exact BurdaThreeDelta.paid i a16
    · exact Forward1175DifferenceFourAdaptiveDelta.paid i a17
    · exact Forward1175DifferenceFourMinusDelta.paid i a18
    · exact BurdaAdjacentDelta.paid i a19
    · exact Forward1175InverseNineDelta.paid i a20
    · exact BurdaAdjacentEvenDelta.paid i a21
    · exact Nine1175H8Delta.paid i a22
    · exact BurdaRational13Delta.paid i a23
    · exact BurdaHistorical13Delta.paid i historical (ShadowBurdaRational13Strict.oldGet i get)
    · exact BurdaCheap13Delta.paid i cheap (ShadowBurdaRational13Strict.oldGet i get)
    · exact BurdaLow13Delta.paid i low (ShadowBurdaRational13Strict.oldGet i get)
    · exact Nine1175HighDelta.paid i high
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : Nine1175HighDelta.RemainingCandidateLocal := by
  have base := K16Rest28Q19LastThreeOneUnion.remaining_iff.mp (restore_local rem)
  have old := RepairDelta.after_active.mp base
  have old := CompressionDelta.after_active.mp old
  have old := Forward1037Delta.after_active.mp old
  have old := Forward471Delta.after_active.mp old
  have old := ForwardDyadicDelta.after_active.mp old
  have old := ForwardDyadicComplementDelta.after_active.mp old
  have old := ForwardDyadic471Delta.after_active.mp old
  have old := Forward1175ThreeDelta.after_active.mp old
  have old := Forward1175NeighborDelta.after_active.mp old
  have old := Forward1175T24Delta.after_active.mp old
  have old := Forward1175V146Delta.after_active.mp old
  have old := Forward1175PointDelta.after_active.mp old
  have old := Forward1175V80Delta.after_active.mp old
  have old := Forward1175DifferenceFourSelectorDelta.after_active.mp old
  have old := BurdaThreeDelta.after_active.mp old
  have old := Forward1175DifferenceFourAdaptiveDelta.after_active.mp old
  have old := Forward1175DifferenceFourMinusDelta.after_active.mp old
  have old := BurdaAdjacentDelta.after_active.mp old
  have old := Forward1175InverseNineDelta.after_active.mp old
  have old := BurdaAdjacentEvenDelta.after_active.mp old
  have old := Nine1175H8Delta.after_active.mp old
  have old := BurdaRational13Delta.after_active.mp old
  have old := BurdaHistorical13Delta.after_active.mp old
  have old := BurdaCheap13Delta.after_active.mp old
  have old := BurdaLow13Delta.after_active.mp old
  exact Nine1175HighDelta.after_active.mp old

theorem after_active : Nine1175HighDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  Nine1175HighDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Nine1175HighDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1, (fresh i hit).2, .inr hit⟩
theorem witness : ∃ i, LiveNow i ∧ ¬Nine1175HighDelta.Updated i ∧ Updated i := by
  obtain ⟨t, _, _, v, _, hit, direct, cheap, _⟩ := ShadowBurdaRational13StrictNetV2.family
  exact ⟨_, (exact_delta_after_active _).mpr ⟨hit,direct,cheap⟩⟩
end BurdaStrict127Delta
