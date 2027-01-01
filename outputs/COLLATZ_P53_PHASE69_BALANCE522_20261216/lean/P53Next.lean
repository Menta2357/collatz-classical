import AuditBalance
namespace P53Balance
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
theorem pending85 : Live 85 := by
  have hu : P53Three.U 85 := by
    apply P53Three.uOfSafe (by unfold P53Three.Safe; decide)
    · generalize eq : 85 = i
      rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> omega
    · generalize eq : 85 = i
      rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at eq <;> omega
  refine ⟨(P53Local521.liveSpec 85).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; decide⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by decide) (by decide) (by decide) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; decide : ¬P53Local322.Target 85) prev
  · exact (by unfold Holdout37.Target; decide : ¬Holdout37.Target 85) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; decide : ¬CollatzResidualBase0Rank0P53Phase39_677.Added 85) last
  · exact (by unfold P53Local29.Target; decide : ¬P53Local29.Target 85) ph29
  · exact (by unfold P53Local376.Target; decide : ¬P53Local376.Target 85) both
  · exact (by unfold P53Local43.Target; decide : ¬P53Local43.Target 85) ph43
  · exact (by unfold P53Local49.Target; decide : ¬P53Local49.Target 85) ph49


theorem x85 : Has (X 85) (-10) := ⟨78,by decide +kernel,by decide +kernel⟩
theorem y85 : Has (Y 85) (-4) := ⟨70,by decide +kernel,by decide +kernel⟩
theorem neg85 : Negative 85 := ⟨-10,-4,x85,y85,by decide⟩

theorem ceiling85 {j : Nat} (odd : j%2=1) (ok : NewDown 85 j) : j≤12 := by
  have h : 1 ≤ AutoRank.wt weights522 j := AutoRank.baseBound _ _
  have g : 2*j+1 ≤ newRank j := by
    have e := Nat.mul_le_mul_right (2*j+1) h
    rw [Nat.one_mul] at e
    exact e
  have bound : j≤14 := by
    have v : newRank 85 = 171 := by decide +kernel
    unfold NewDown at ok
    omega
  by_cases eq : j=13
  · subst j
    exact False.elim ((by unfold NewDown; decide +kernel : ¬NewDown 85 13) ok)
  · omega

theorem obstruction85 {js} (chain : Route 85 js)
    (checks : ∀ j ∈ js, j%2=1 ∧ NewDown 85 j) : False :=
  negativeExcludes neg85 (compose chain fun j h =>
    smallOdd (checks j h).1 (ceiling85 (checks j h).1 (checks j h).2))

theorem noCoverage522 :
    ¬ (∀ a, Live a → ∃ js, Route a js ∧ ∀ j ∈ js, j%2=1 ∧ NewDown a j) := by
  intro all
  obtain ⟨js,chain,h⟩ := all 85 pending85
  exact obstruction85 chain h
end P53Balance

