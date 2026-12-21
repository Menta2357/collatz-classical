import Phase829Books

namespace Phase829Sources
open P53Balance (Live)
open Phase829Books
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

private def Phase (i : Nat) : Prop :=
  i%2048=1489 ∨ i%2048=621 ∨ i%2048=1813 ∨ i%2048=2021 ∨
  i%2048=1417 ∨ i%2048=1491 ∨ i%2048=1659 ∨ i%2048=1977 ∨
  i%2048=85 ∨ i%2048=1161 ∨ i%2048=1189 ∨ i%2048=467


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
    Phase829.Source i := by
  constructor
  · constructor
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
  · unfold Phase at hp
    omega

theorem r0_source1 (u : Nat) : Phase829.Source (r0_s1 u) :=
  sourceOfPhase (by unfold Phase r0_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r0_source2 (u : Nat) : Phase829.Source (r0_s2 u) :=
  sourceOfPhase (by unfold Phase r0_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r0_source3 (u : Nat) : Phase829.Source (r0_s3 u) :=
  sourceOfPhase (by unfold Phase r0_s3; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r0_source4 (u : Nat) : Phase829.Source (r0_s4 u) :=
  sourceOfPhase (by unfold Phase r0_s4; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r0_source5 (u : Nat) : Phase829.Source (r0_s5 u) :=
  sourceOfPhase (by unfold Phase r0_s5; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r0_source6 (u : Nat) : Phase829.Source (r0_s6 u) :=
  sourceOfPhase (by unfold Phase r0_s6; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1_source1 (u : Nat) : Phase829.Source (r1_s1 u) :=
  sourceOfPhase (by unfold Phase r1_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem r1_source2 (u : Nat) : Phase829.Source (r1_s2 u) :=
  sourceOfPhase (by unfold Phase r1_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem even_source1 (u : Nat) : Phase829.Source (even_s1 u) :=
  sourceOfPhase (by unfold Phase even_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem even_source2 (u : Nat) : Phase829.Source (even_s2 u) :=
  sourceOfPhase (by unfold Phase even_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem row308_source1 (u : Nat) : Phase829.Source (row308_s1 u) :=
  sourceOfPhase (by unfold Phase row308_s1; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

theorem row308_source2 (u : Nat) : Phase829.Source (row308_s2 u) :=
  sourceOfPhase (by unfold Phase row308_s2; omega)
    (P53Three.affineSafe _ _ u (by unfold P53Three.AffineSafe; decide +kernel))

end Phase829Sources
