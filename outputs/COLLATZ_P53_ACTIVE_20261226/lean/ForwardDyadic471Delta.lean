import ForwardDyadicComplementDelta
import ShadowDyadic471AdmissionExactV2

namespace ForwardDyadic471Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted

def a (u : Nat) : Nat := 188887 + 524288*u

def Added (i : Nat) : Prop :=
  ∃ u : Nat, u % 3 ≠ 2 ∧ u % 27 ≠ 7 ∧ u % 4782969 ≠ 2361195 ∧ i = a u

def Updated (i : Nat) : Prop := ForwardDyadicComplementDelta.Updated i ∨ Added i
def RemainingCandidateLocal : Prop := Rest Updated

theorem support_guard (u : Nat) :
    (LiveNow (a u) ∧ ¬Forward471Delta.Added (a u)) ↔
      (u % 3 ≠ 2 ∧ u % 27 ≠ 7) ∧ u % 4782969 ≠ 2361195 :=
  ShadowDyadic471AdmissionExactV2.liveOutsideOriginalIff u

private theorem certificate (i : Nat) (added : Added i) :
    LiveNow i ∧ ¬ForwardDyadicComplementDelta.Updated i ∧ (Rest28Triple.Get i → Transfer i) := by
  obtain ⟨u, h3, h27, hOld, rfl⟩ := added
  obtain ⟨live, compression, old1037, old471, off1037, off1663, pay⟩ :=
    ShadowDyadic471ActiveV2.net u h3 h27 hOld
  refine ⟨live, ?_, pay⟩
  rintro (((((old | original1037) | original471) | dyadic) | complement))
  · exact compression old
  · exact old1037 original1037
  · exact old471 original471
  · rcases dyadic with ⟨v, _, _, eq⟩ | ⟨v, _, eq⟩
    · exact off1037 ⟨v, eq⟩
    · exact off1663 ⟨v, eq⟩
  · rcases complement with ⟨v, _, _, eq⟩ | ⟨v, _, _, eq⟩
    · exact off1037 ⟨v, eq⟩
    · exact off1663 ⟨v, eq⟩

theorem fresh (i : Nat) (added : Added i) : LiveNow i ∧ ¬ForwardDyadicComplementDelta.Updated i :=
  ⟨(certificate i added).1, (certificate i added).2.1⟩

theorem paid (i : Nat) (added : Added i) (get : Rest28Triple.Get i) : Transfer i :=
  (certificate i added).2.2 get

private def Extension (i : Nat) : Prop :=
  LastEvenDelta.Added i ∨ NexoR7Delta.Added i ∨ RepairDelta.Added i ∨
    CompressionDelta.Added i ∨ Forward1037Delta.Added i ∨ Forward471Delta.Added i ∨
    ForwardDyadicDelta.Added i ∨ ForwardDyadicComplementDelta.Added i ∨ Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, ForwardDyadicComplementDelta.Updated, ForwardDyadicDelta.Updated,
    Forward471Delta.Updated, Forward1037Delta.Updated, CompressionDelta.Updated,
    RepairDelta.Updated, NexoR7Delta.Updated, LastEvenDelta.Updated, Extension, or_assoc]

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith Extension
  · intro i hit get
    rcases hit with last | r7 | repair | compression | original1037 | original471 | dyadic | complement | new
    · exact LastEvenDelta.paid i last get
    · exact NexoR7Delta.paid i r7 get
    · exact RepairDelta.paid i repair get
    · exact CompressionDelta.paid i compression get
    · obtain ⟨t, rfl⟩ := original1037
      exact (Forward1037Delta.net t).2.2
    · exact Forward471Delta.paid i original471 get
    · exact ForwardDyadicDelta.paid i dyadic
    · exact ForwardDyadicComplementDelta.paid i complement
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : ForwardDyadicComplementDelta.RemainingCandidateLocal :=
  (K16Rest28Q19LastThreeOneUnion.remaining_iff.trans
    (RepairDelta.after_active.trans
      (CompressionDelta.after_active.trans
        (Forward1037Delta.after_active.trans
          (Forward471Delta.after_active.trans
            (ForwardDyadicDelta.after_active.trans ForwardDyadicComplementDelta.after_active)))))).mp
    (restore_local rem)

theorem after_active : ForwardDyadicComplementDelta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i live out => rem i live (fun old => out (.inl old)), restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ RemainingCandidateLocal :=
  ForwardDyadicComplementDelta.convergence_iff_remaining.trans after_active

theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬ForwardDyadicComplementDelta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_, out, old | hit⟩
    · exact (out old).elim
    · exact hit
  · intro hit
    exact ⟨(fresh i hit).1, (fresh i hit).2, .inr hit⟩

theorem witness188887 : LiveNow 188887 ∧ ¬ForwardDyadicComplementDelta.Updated 188887 ∧ Updated 188887 :=
  (exact_delta_after_active _).mpr ⟨0, by decide, by decide, by decide, rfl⟩
end ForwardDyadic471Delta
