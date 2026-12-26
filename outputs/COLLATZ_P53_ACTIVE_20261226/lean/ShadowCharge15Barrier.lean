import ShadowChargeConstruct8191

namespace ShadowCharge15Barrier
open P53Balance TerrasClock CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem floor (j : Nat) : 2*j+1 ≤ newRank j := by
  have h : 1 ≤ AutoRank.wt weights522 j := AutoRank.baseBound _ _
  have g := Nat.mul_le_mul_right (2*j+1) h
  rw [Nat.one_mul] at g
  exact g

theorem exactPrice15 : newRank 15=31 := by decide +kernel
theorem not1 : ¬NewDown 15 1 := by unfold NewDown; decide +kernel
theorem only02 {j : Nat} (h : NewDown 15 j) : j=0 ∨ j=2 := by
  have f := floor j
  have c : j≤2 := by unfold NewDown at h; rw [exactPrice15] at h; omega
  have ne : j≠1 := by intro e; subst j; exact not1 h
  omega

theorem positiveLeaf {j : Nat} (h : NewDown 15 j) : Nonneg j := by
  rcases only02 h with rfl|rfl
  · exact certify (k:=1) (l:=6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact certify (k:=3) (l:=16) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem neg15 : Negative 15 := by
  exact ⟨-10,1,⟨66,by decide +kernel,by decide +kernel⟩,
    ⟨39,by decide +kernel,by decide +kernel⟩,by decide⟩

/-- No directed balanced affine route via arbitrary many strictly cheaper leaves
    at the base 15, with no restriction on number of clocks. -/
theorem impossible {js : List Nat} (r : Route 15 js)
    (hs : ∀ j ∈ js, NewDown 15 j) : False :=
  negativeExcludes neg15 (compose r fun j hj => positiveLeaf (hs j hj))
end ShadowCharge15Barrier
