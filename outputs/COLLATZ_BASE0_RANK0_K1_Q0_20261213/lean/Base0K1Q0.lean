import CollatzResidualBase0Rank0K1

namespace Base0K1Q0

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (z : Nat) := 3249+679477248*z
def u (z : Nat) := 405+84934656*z
def Removed (i : Nat) : Prop := ∃ z, i=a z

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Removed i → Transfer i

theorem aX (z : Nat) :
    Path (X (a z)) 13 (290+60466176*z) 5 6673 "OEEEEEOEOOOEE" := by
  have book : Path 9749 13 290 5 6673 "OEEEEEOEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a z)=9749+2038431744*z by unfold X a; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) z

theorem uX (z : Nat) :
    Path (X (u z)) 10 (290+60466176*z) 5 1229 "OEOEOEEOEO" := by
  have book : Path 1217 10 290 5 1229 "OEOEOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (u z)=1217+254803968*z by unfold X u; omega]
  exact liftAffine (z:=248832) book (by decide) (by decide) z

theorem aY (z : Nat) :
    Path (Y (a z)) 23 (1853+387420489*z) 11 681403 "OOOOOOEOEOEEOEEEOEOEEEE" := by
  have book : Path 87743 23 1853 11 681403 "OOOOOOEOEOEEOEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a z)=87743+18345885696*z by unfold Y a; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

theorem uY (z : Nat) :
    Path (Y (u z)) 20 (1853+387420489*z) 11 2365943 "OOEOEEEOOOEOEEOOOEEO" := by
  have book : Path 10955 20 1853 11 2365943 "OOEOEEEOOOEOEEOOOEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u z)=10955+2293235712*z by unfold Y u; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

theorem price (z : Nat) : u z < a z := by unfold u a; omega

theorem a_old_index (z : Nat) : a z=Base0K1FirstCut.a (196608*z) := by
  unfold a Base0K1FirstCut.a
  omega

theorem uNeighbor (z c : Nat) (entry : u z=4*c+1) :
    (81*c+25)%32=14 := by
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
    · have blocked := uNeighbor z c entry
      rw [Nat.mul_assoc] at book
      omega

theorem removed_phase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨z,rfl⟩
  unfold a
  omega

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧
    ¬Base0Direct27.Direct (a z) ∧ ¬Excluded (a z) ∧
    a z%128≠103 ∧ ¬Base0K1FirstCut.Retired (a z) ∧ Removed (a z) := by
  refine ⟨by unfold a; omega, ?_, by unfold a; omega, ?_, ?_,
    by unfold a; omega, ?_, ⟨z,rfl⟩⟩
  · rw [a_old_index]
    exact Base0K1FirstCut.aEligible _
  · rw [a_old_index]
    exact Base0K1FirstCut.aNotDirect _
  · intro hit
    have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a at old
    omega
  · rintro ⟨q,nonzero,eq⟩
    have same : q=196608*z := by
      unfold a Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    omega

theorem source_transfer (rem : Remaining0) (z : Nat) : Transfer (u z) := by
  by_cases direct : Base0Direct27.Direct (u z)
  · exact Base0Direct27.transfer _ direct
  · refine rem (u z) (by unfold u; omega) (uEligible z)
      (by unfold u; omega) direct ?_ (by unfold u; omega) ?_ ?_
    · intro hit
      have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold u at old
      omega
    · intro hit
      have old := Base0K1FirstCut.retired_phase hit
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

theorem transferFamily (rem : Remaining0) (z : Nat) : Transfer (a z) := by
  intro hx
  have hux : Converges (X (u z)) :=
    (pathConv (uX z)).mpr ((pathConv (aX z)).mp hx)
  have huy : Converges (Y (u z)) := (source_transfer rem z) hux
  exact (pathConv (aY z)).mpr ((pathConv (uY z)).mp huy)

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld
  by_cases removed : Removed i
  · obtain ⟨z,eq⟩ := removed
    rw [eq]
    exact transferFamily rem z
  · exact rem i odd eligible no15 noDirect outside no103 noOld removed

theorem q3_outside :
    ¬Base0K1FirstCut.Retired (Base0K1FirstCut.a 3) ∧
    ¬Removed (Base0K1FirstCut.a 3) := by
  constructor
  · rintro ⟨q,nonzero,eq⟩
    have same : q=3 := by unfold Base0K1FirstCut.a at eq; omega
    rw [same] at nonzero
    omega
  · rintro ⟨z,eq⟩
    unfold Base0K1FirstCut.a a at eq
    omega

end Base0K1Q0
