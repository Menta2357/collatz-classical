import P53Calls322

namespace P53Local322
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open CollatzResidualBase0Rank0P53Phase21_25 (Prior Added)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Witness families that meet the exact eligibility hypotheses of the
    integrated parent, before any future use of the local rules. -/
def Live (i : Nat) : Prop := P53Weighted.Need i ∧ ¬(Prior i ∨ Added i) ∧ Target i

private theorem liveAux {i : Nat}
    (phase : i%4096=1 ∨ i%4096=27 ∨ i%4096=31) (hs : P53Three.Safe i) :
    Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,eq,_,test⟩
      cases pre <;> try omega
      cases h with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at eq test
        omega
      | succ h =>
        rw [Nat.pow_succ',Nat.mul_assoc] at eq
        omega
    · rintro ⟨_,_,_,_,_,row,_,_,_⟩
      cases row <;> unfold A11Favorable.a at phase <;> omega
  refine ⟨hu.1,?_,by unfold Target; omega⟩
  rintro (((old | (seven | e199)) | h13) | (h21 | h25))
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega

theorem live1 (t : Nat) : Live (1+110592*t) :=
  liveAux (by omega) (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

theorem live27 (t : Nat) : Live (27+110592*t) :=
  liveAux (by omega) (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

theorem live31 (t : Nat) : Live (31+110592*t) :=
  liveAux (by omega) (P53Three.affineSafe _ _ _ (by unfold P53Three.AffineSafe; decide))

/-- The excluded ternary branch of phase 1 is outside Need. -/
theorem excludedOne (t : Nat) : ¬ P53Weighted.Need (4097+6144*t) := by
  intro hn
  have h := needTernary hn
  omega

end P53Local322
