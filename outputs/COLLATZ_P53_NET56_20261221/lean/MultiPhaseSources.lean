import MultiPhaseBooks

namespace MultiPhaseSources
open P53Balance (Live)
open MultiPhaseBooks
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

private def Phase (i : Nat) : Prop :=
  i%2048=1905 ∨ i%2048=997 ∨ i%2048=1821 ∨ i%2048=679 ∨
  i%2048=1899 ∨ i%2048=529 ∨ i%2048=141 ∨ i%2048=637 ∨
  i%2048=1845 ∨ i%2048=1755 ∨ i%2048=1813 ∨ i%2048=1521 ∨
  i%2048=1697 ∨ i%2048=467 ∨ i%2048=2021 ∨ i%2048=83 ∨
  i%2048=811 ∨ i%2048=441 ∨ i%2048=829 ∨ i%2048=215 ∨
  i%2048=753 ∨ i%2048=319 ∨ i%2048=211 ∨ i%2048=107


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
    MultiPhase523.Source i := by
  constructor
  · constructor
    · by_cases hd : Base0Direct27.Direct i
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
    · unfold Phase at hp
      omega
  · intro hblock
    unfold MultiPhase523.Block at hblock
    unfold Phase at hp
    omega

theorem r2041_source1 (u : Nat) : MultiPhase523.Source (r2041_s1 u) :=
  sourceOfPhase (by unfold Phase r2041_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r2041_source2 (u : Nat) : MultiPhase523.Source (r2041_s2 u) :=
  sourceOfPhase (by unfold Phase r2041_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r2041_source3 (u : Nat) : MultiPhase523.Source (r2041_s3 u) :=
  sourceOfPhase (by unfold Phase r2041_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r2041_source4 (u : Nat) : MultiPhase523.Source (r2041_s4 u) :=
  sourceOfPhase (by unfold Phase r2041_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r2041_source5 (u : Nat) : MultiPhase523.Source (r2041_s5 u) :=
  sourceOfPhase (by unfold Phase r2041_s5; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source1 (u : Nat) : MultiPhase523.Source (r555_s1 u) :=
  sourceOfPhase (by unfold Phase r555_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source2 (u : Nat) : MultiPhase523.Source (r555_s2 u) :=
  sourceOfPhase (by unfold Phase r555_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source3 (u : Nat) : MultiPhase523.Source (r555_s3 u) :=
  sourceOfPhase (by unfold Phase r555_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source4 (u : Nat) : MultiPhase523.Source (r555_s4 u) :=
  sourceOfPhase (by unfold Phase r555_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source5 (u : Nat) : MultiPhase523.Source (r555_s5 u) :=
  sourceOfPhase (by unfold Phase r555_s5; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r555_source6 (u : Nat) : MultiPhase523.Source (r555_s6 u) :=
  sourceOfPhase (by unfold Phase r555_s6; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239a_source1 (u : Nat) : MultiPhase523.Source (r1239a_s1 u) :=
  sourceOfPhase (by unfold Phase r1239a_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239a_source2 (u : Nat) : MultiPhase523.Source (r1239a_s2 u) :=
  sourceOfPhase (by unfold Phase r1239a_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239a_source3 (u : Nat) : MultiPhase523.Source (r1239a_s3 u) :=
  sourceOfPhase (by unfold Phase r1239a_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239b_source1 (u : Nat) : MultiPhase523.Source (r1239b_s1 u) :=
  sourceOfPhase (by unfold Phase r1239b_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239b_source2 (u : Nat) : MultiPhase523.Source (r1239b_s2 u) :=
  sourceOfPhase (by unfold Phase r1239b_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239b_source3 (u : Nat) : MultiPhase523.Source (r1239b_s3 u) :=
  sourceOfPhase (by unfold Phase r1239b_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1239b_source4 (u : Nat) : MultiPhase523.Source (r1239b_s4 u) :=
  sourceOfPhase (by unfold Phase r1239b_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405a_source1 (u : Nat) : MultiPhase523.Source (r405a_s1 u) :=
  sourceOfPhase (by unfold Phase r405a_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405a_source2 (u : Nat) : MultiPhase523.Source (r405a_s2 u) :=
  sourceOfPhase (by unfold Phase r405a_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405a_source3 (u : Nat) : MultiPhase523.Source (r405a_s3 u) :=
  sourceOfPhase (by unfold Phase r405a_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405a_source4 (u : Nat) : MultiPhase523.Source (r405a_s4 u) :=
  sourceOfPhase (by unfold Phase r405a_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405b_source1 (u : Nat) : MultiPhase523.Source (r405b_s1 u) :=
  sourceOfPhase (by unfold Phase r405b_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405b_source2 (u : Nat) : MultiPhase523.Source (r405b_s2 u) :=
  sourceOfPhase (by unfold Phase r405b_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405b_source3 (u : Nat) : MultiPhase523.Source (r405b_s3 u) :=
  sourceOfPhase (by unfold Phase r405b_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405b_source4 (u : Nat) : MultiPhase523.Source (r405b_s4 u) :=
  sourceOfPhase (by unfold Phase r405b_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r405b_source5 (u : Nat) : MultiPhase523.Source (r405b_s5 u) :=
  sourceOfPhase (by unfold Phase r405b_s5; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

end MultiPhaseSources
