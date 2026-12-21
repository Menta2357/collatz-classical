import Phase51RouteBooks

namespace Phase51Sources
open P53Balance (Live)
open Phase51RouteBooks
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

private def Phase (i : Nat) : Prop :=
  i%2048=2021 ∨ i%2048=763 ∨ i%2048=1697 ∨ i%2048=415 ∨
  i%2048=1969 ∨ i%2048=1107 ∨ i%2048=1803 ∨ i%2048=857 ∨
  i%2048=1687 ∨ i%2048=1491

private theorem actual {i : Nat} (hp : Phase i) (hs : P53Three.Safe i)
    (nd : ¬Base0Direct27.Direct i)
    (nf : ¬CollatzResidualBase0Rank0A11Favorable.Removed i) : Live i := by
  have hu : P53Three.U i := P53Three.uOfSafe hs nd nf
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,
    by unfold P53Local521.Target; unfold Phase at hp; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by unfold Phase at hp; omega)
      (by unfold Phase at hp; omega) (by unfold Phase at hp; omega) old
  · unfold Phase at hp; omega
  · unfold P53E199.Family at e199
    unfold Phase at hp
    omega
  · unfold Phase at hp; omega
  · unfold Phase at hp; omega
  · unfold Phase at hp; omega
  · exact (by unfold P53Local322.Target; unfold Phase at hp; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; unfold Phase at hp; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; unfold Phase at hp; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; unfold Phase at hp; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; unfold Phase at hp; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; unfold Phase at hp; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; unfold Phase at hp; omega : ¬P53Local49.Target i) ph49

private theorem sourceOfPhase {i : Nat} (hp : Phase i) (hs : P53Three.Safe i) :
    Phase51Adapter.Source i := by
  by_cases hd : Base0Direct27.Direct i
  · exact Or.inl hd
  by_cases hf : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact Or.inr (Or.inl hf)
  have hl := actual hp hs hd hf
  have old := ((P53Local521.liveSpec i).mp hl.1).2
  refine Or.inr (Or.inr ⟨hs,old,hl.2,?_,?_⟩)
  · intro h
    unfold Phase at hp
    omega
  · intro h
    unfold Phase at hp
    omega

theorem r0_source1 (u : Nat) : Phase51Adapter.Source (r0_s1 u) :=
  sourceOfPhase (by unfold Phase r0_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r0_source2 (u : Nat) : Phase51Adapter.Source (r0_s2 u) :=
  sourceOfPhase (by unfold Phase r0_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r0_source3 (u : Nat) : Phase51Adapter.Source (r0_s3 u) :=
  sourceOfPhase (by unfold Phase r0_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r0_source4 (u : Nat) : Phase51Adapter.Source (r0_s4 u) :=
  sourceOfPhase (by unfold Phase r0_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r2_source1 (u : Nat) : Phase51Adapter.Source (r2_s1 u) :=
  sourceOfPhase (by unfold Phase r2_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r2_source2 (u : Nat) : Phase51Adapter.Source (r2_s2 u) :=
  sourceOfPhase (by unfold Phase r2_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r2_source3 (u : Nat) : Phase51Adapter.Source (r2_s3 u) :=
  sourceOfPhase (by unfold Phase r2_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r2_source4 (u : Nat) : Phase51Adapter.Source (r2_s4 u) :=
  sourceOfPhase (by unfold Phase r2_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r2_source5 (u : Nat) : Phase51Adapter.Source (r2_s5 u) :=
  sourceOfPhase (by unfold Phase r2_s5; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))
theorem r2_source6 (u : Nat) : Phase51Adapter.Source (r2_s6 u) :=
  sourceOfPhase (by unfold Phase r2_s6; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

end Phase51Sources
