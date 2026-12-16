import CollatzResidualBase0Rank0K1Q3

namespace Base0K1Q6

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def q (z : Nat) := 6+13510798882111488*z
def a (z : Nat) := 23985+46693320936577302528*z
def u (z : Nat) := 7105+13835058055282163712*z
def Removed (i : Nat) : Prop := ∃ z, i=a z

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Removed i → Transfer i

theorem aX (z : Nat) :
    Path (X (a z)) 12 (1424+2770135983297921024*z) 4 4187
      "OEEEEEOEEOEO" := by
  have book : Path 71957 12 1424 4 4187 "OEEEEEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a z)=71957+140079962809731907584*z by unfold X a; omega]
  exact liftAffine (z:=34199209670344704) book (by decide) (by decide) z

theorem uX (z : Nat) :
    Path (X (u z)) 15 (1424+2770135983297921024*z) 7 41353
      "OEEEOEEOOEOOOEE" := by
  have book : Path 21317 15 1424 7 41353 "OEEEOEEOOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (u z)=21317+41505174165846491136*z by unfold X u; omega]
  exact liftAffine (z:=1266637395197952) book (by decide) (by decide) z

theorem aY (z : Nat) :
    Path (Y (a z)) 59 (695+1350851717672992089*z) 31 625666316450987755
      "OOOOOOEOOOEEOOEEEOEEEOEOEEOEEOEEOOEOOOEOEEEOOOEOEEOOOEEOOEE" := by
  have book : Path 647615 59 695 31 625666316450987755
      "OOOOOOEOOOEEOOEEEOEEEOEOEEOEEOEEOOEOOOEOEEEOOOEOEEOOOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a z)=647615+1260719665287587168256*z by unfold Y a; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

theorem uY (z : Nat) :
    Path (Y (u z)) 62 (695+1350851717672992089*z) 34 5521087817504997785
      "OOOOEOOEEEOEOOOEOOEEEOOEOEOOOOOOEEEOOEOEOEEEOEOOEEOOEOOEEEEOEO" := by
  have book : Path 191855 62 695 34 5521087817504997785
      "OOOOEOOEEEOEOOOEOOEEEOOEOEOOOOOOEEEOOEOEOEEEOEOOEEOOEOOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u z)=191855+373546567492618420224*z by unfold Y u; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) z

theorem price (z : Nat) : u z < a z := by unfold u a; omega

theorem q_phase (z : Nat) : q z%196608=6 := by unfold q; omega
theorem u_phase (z : Nat) : u z%128=65 := by unfold u; omega

theorem a_old_index (z : Nat) : a z=Base0K1FirstCut.a (q z) := by
  unfold a q Base0K1FirstCut.a
  omega

theorem u_source (z : Nat) : u z=961+1024*q z := by
  unfold u q
  omega

theorem uNeighborMod (z c : Nat) (entry : u z=4*c+1) :
    (81*c+25)%32=9 := by
  unfold u at entry
  omega

theorem uEligible (z : Nat) : Eligible0 (u z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    unfold u at hm
    omega
  · rintro ⟨m, hm⟩
    unfold u at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold u at entry
      omega
    · have modular := uNeighborMod z c entry
      rw [Nat.mul_assoc] at book
      omega

theorem removed_phase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨z,rfl⟩
  unfold a
  omega

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧
    ¬Base0Direct27.Direct (a z) ∧ ¬Excluded (a z) ∧
    a z%128≠103 ∧ ¬Base0K1FirstCut.Retired (a z) ∧
    ¬Base0K1Q0.Removed (a z) ∧ ¬Base0K1Q3.Removed (a z) ∧ Removed (a z) := by
  refine ⟨by unfold a; omega, ?_, by unfold a; omega, ?_, ?_,
    by unfold a; omega, ?_, ?_, ?_, ⟨z,rfl⟩⟩
  · rw [a_old_index]
    exact Base0K1FirstCut.aEligible _
  · rw [a_old_index]
    exact Base0K1FirstCut.aNotDirect _
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a at old
    omega
  · rintro ⟨j,nonzero,eq⟩
    have same : j=q z := by
      rw [a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    unfold q at nonzero
    omega
  · rintro ⟨v,eq⟩
    have same : q z=196608*v := by
      rw [a_old_index] at eq
      unfold Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    unfold q at same
    omega
  · rintro ⟨v,eq⟩
    have same : q z=Base0K1Q3.q v := by
      rw [a_old_index] at eq
      rw [Base0K1Q3.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph1 := q_phase z
    have ph2 := Base0K1Q3.q_phase v
    omega

theorem source_transfer (rem : Remaining0) (z : Nat) : Transfer (u z) := by
  by_cases direct : Base0Direct27.Direct (u z)
  · exact Base0Direct27.transfer _ direct
  · refine rem (u z) (by unfold u; omega) (uEligible z)
      (by unfold u; omega) direct ?_ (by unfold u; omega) ?_ ?_ ?_ ?_
    · intro hit
      have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold u at old
      omega
    · intro hit
      have old := Base0K1FirstCut.retired_phase hit
      unfold u at old
      omega
    · intro hit
      have old := Base0K1Q0.removed_phase hit
      unfold u at old
      omega
    · intro hit
      have old := Base0K1Q3.removed_phase hit
      unfold u at old
      omega
    · intro hit
      have old := removed_phase hit
      unfold u at old
      omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem twoMeetings {a u : Nat} {m n : Nat}
    {k₁ k₂ k₃ k₄ o₁ o₂ o₃ o₄ B₁ B₂ B₃ B₄ : Nat}
    {w₁ w₂ w₃ w₄ : String}
    (ax : Path (X a) k₁ m o₁ B₁ w₁)
    (ux : Path (X u) k₂ m o₂ B₂ w₂)
    (ay : Path (Y a) k₃ n o₃ B₃ w₃)
    (uy : Path (Y u) k₄ n o₄ B₄ w₄)
    (pay : Transfer u) : Transfer a := by
  intro hx
  have hux : Converges (X u) := (pathConv ux).mpr ((pathConv ax).mp hx)
  have huy : Converges (Y u) := pay hux
  exact (pathConv ay).mpr ((pathConv uy).mp huy)

theorem transferFamily (rem : Remaining0) (z : Nat) : Transfer (a z) := by
  exact twoMeetings (aX z) (uX z) (aY z) (uY z) (source_transfer rem z)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1Q3.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3
  by_cases removed : Removed i
  · obtain ⟨z,eq⟩ := removed
    rw [eq]
    exact transferFamily rem z
  · exact rem i odd eligible no15 noDirect outside no103 noOld noQ0 noQ3 removed

end Base0K1Q6
