import CollatzResidualBase0Rank0K1L15Exit147

namespace Base0K1Q9

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def q (z : Nat) := 9+201326592*z
def a (z : Nat) := 34353+695784701952*z
def b (z : Nat) := 4293+86973087744*z
def Removed (i : Nat) : Prop := ∃ z, i=a z

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Removed i → Transfer i

theorem aX (z : Nat) :
    Path (X (a z)) 13 (9173+185752092672*z) 6 13747
      "OEEEEEOOOOOEE" := by
  have book : Path 103061 13 9173 6 13747 "OEEEEEOOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a z)=103061+2087354105856*z by unfold X a; omega]
  exact liftAffine (z:=254803968) book (by decide) (by decide) z

theorem bX (z : Nat) :
    Path (X (b z)) 10 (9173+185752092672*z) 6 2903
      "OEOEEOOOEO" := by
  have book : Path 12881 10 9173 6 2903 "OEOEEOOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (b z)=12881+260919263232*z by unfold X b; omega]
  exact liftAffine (z:=254803968) book (by decide) (by decide) z

theorem aY (z : Nat) :
    Path (Y (a z)) 33 (1550+31381059609*z) 15 5055580843
      "OOOOOOEEOEEEOEEEEEOOOOEOEEOEEEEEO" := by
  have book : Path 927551 33 1550 15 5055580843
      "OOOOOOEEOEEEOEEEEEOOOOEOEEOEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a z)=927551+18786186952704*z by unfold Y a; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

theorem bY (z : Nat) :
    Path (Y (b z)) 30 (1550+31381059609*z) 15 816689783
      "OOEOOOEEOEEOOEEOEEOEOEOEOEOOEE" := by
  have book : Path 115931 30 1550 15 816689783
      "OOEOOOEEOEEOOEEOEEOEOEOEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b z)=115931+2348273369088*z by unfold Y b; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) z

theorem price (z : Nat) : b z<a z := by unfold a b; omega
theorem bEquation (z : Nat) : a z=8*b z+9 := by unfold a b; omega
theorem qPhase (z : Nat) : q z%196608=9 := by unfold q; omega
theorem qThree (z : Nat) : q z%3=0 := by unfold q; omega
theorem qH4 (z : Nat) : (687+729*q z)%32=16 := by unfold q; omega
theorem bPhase (z : Nat) : b z%128=69 := by unfold b; omega

theorem aOldIndex (z : Nat) : a z=Base0K1FirstCut.a (q z) := by
  unfold a q Base0K1FirstCut.a
  omega

theorem bNeighborMod (z c : Nat) (entry : b z=4*c+1) :
    (81*c+25)%32=26 := by
  unfold b at entry
  omega

theorem bEligible (z : Nat) : Eligible0 (b z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold b at hm
    omega
  · rintro ⟨m,hm⟩
    unfold b at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold b at entry
      omega
    · have modular := bNeighborMod z c entry
      rw [Nat.mul_assoc] at book
      omega

theorem removedPhase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨z,rfl⟩
  unfold a
  omega

private theorem bNotHigh (z q' : Nat)
    (eq : b z=Base0K1L15.a q') : False := by
  unfold b Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem sourceTransfer (rem : Remaining0) (z : Nat) : Transfer (b z) := by
  by_cases direct : Base0Direct27.Direct (b z)
  · exact Base0Direct27.transfer _ direct
  · refine rem (b z) (by unfold b; omega) (bEligible z)
      (by unfold b; omega) direct ?_ (by unfold b; omega) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1Q0.removed_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1Q3.removed_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1Q6.removed_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1L15.direct17_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1L15.removed_phase hit
      unfold b at ph
      omega
    · intro hit
      have ph := Base0K1L15Odds.removed_phase hit
      unfold b at ph
      omega
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact bNotHigh z q' eq
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact bNotHigh z q' eq
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact bNotHigh z q' eq
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact bNotHigh z q' eq
    · intro hit
      have ph := removedPhase hit
      unfold b at ph
      omega

private theorem highImpossible (z q' n d : Nat)
    (eq : a z=Base0K1L15.a q')
    (entry : 687+729*q'=2^(18+n)*d) : False := by
  have same : q'=q z := by
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    unfold q
    omega
  have ph := Base0K1Direct17.qPhase2 entry
  rw [same] at ph
  unfold q at ph
  omega

private theorem highReserveImpossible (z q' n d t : Nat)
    (eq : a z=Base0K1L15.a q')
    (reserve : Base0K1L15.Reserve q' n d t) : False := by
  exact highImpossible z q' n d eq reserve.2.2.1

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧
    ¬Base0Direct27.Direct (a z) ∧ ¬Excluded (a z) ∧ a z%128≠103 ∧
    ¬Base0K1FirstCut.Retired (a z) ∧ ¬Base0K1Q0.Removed (a z) ∧
    ¬Base0K1Q3.Removed (a z) ∧ ¬Base0K1Q6.Removed (a z) ∧
    ¬Base0K1Direct17.Removed (a z) ∧ ¬Base0K1L15.Removed (a z) ∧
    ¬Base0K1L15Odds.Removed (a z) ∧ ¬Base0K1L15Even24.Removed (a z) ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed (a z) ∧
    ¬Base0K1L15Even12.Removed (a z) ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed (a z) ∧ Removed (a z) := by
  refine ⟨by unfold a; omega, ?_, by unfold a; omega, ?_, ?_,
    by unfold a; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨z,rfl⟩⟩
  · rw [aOldIndex]
    exact Base0K1FirstCut.aEligible _
  · rw [aOldIndex]
    exact Base0K1FirstCut.aNotDirect _
  · intro hit
    have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a at ph
    omega
  · rintro ⟨v,nonzero,eq⟩
    have same : v=q z := by
      rw [aOldIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    exact nonzero (qThree z)
  · rintro ⟨v,eq⟩
    have same : q z=196608*v := by
      rw [aOldIndex] at eq
      unfold Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    have ph := qPhase z
    omega
  · rintro ⟨v,eq⟩
    have same : q z=Base0K1Q3.q v := by
      rw [aOldIndex,Base0K1Q3.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := qPhase z
    have old := Base0K1Q3.q_phase v
    omega
  · rintro ⟨v,eq⟩
    have same : q z=Base0K1Q6.q v := by
      rw [aOldIndex,Base0K1Q6.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := qPhase z
    have old := Base0K1Q6.q_phase v
    omega
  · rintro ⟨q',n,d,M,eq,good⟩
    exact highImpossible z q' n d eq good.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact highReserveImpossible z q' n d t eq good.1

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

private theorem twoMeetings {a b : Nat} {m n : Nat}
    {k₁ k₂ k₃ k₄ o₁ o₂ o₃ o₄ B₁ B₂ B₃ B₄ : Nat}
    {w₁ w₂ w₃ w₄ : String}
    (ax : Path (X a) k₁ m o₁ B₁ w₁)
    (bx : Path (X b) k₂ m o₂ B₂ w₂)
    (ay : Path (Y a) k₃ n o₃ B₃ w₃)
    (byPath : Path (Y b) k₄ n o₄ B₄ w₄)
    (pay : Transfer b) : Transfer a := by
  intro hx
  have hbx : Converges (X b) := (pathConv bx).mpr ((pathConv ax).mp hx)
  have hby : Converges (Y b) := pay hbx
  exact (pathConv ay).mpr ((pathConv byPath).mp hby)

theorem transferFamily (rem : Remaining0) (z : Nat) : Transfer (a z) := by
  exact twoMeetings (aX z) (bX z) (aY z) (bY z) (sourceTransfer rem z)

theorem restore (rem : Remaining0) :
    CollatzResidualBase0Rank0K1L15Exit147.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
    noDirect17 noL15 noOdds no24 noAdaptive no12 noExit
  by_cases hit : Removed i
  · rcases hit with ⟨z,rfl⟩
    exact transferFamily rem z
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit hit

theorem fresh34353 :
    34353%2=1 ∧ Eligible0 34353 ∧ 34353%32≠15 ∧
    ¬Base0Direct27.Direct 34353 ∧ ¬Excluded 34353 ∧ 34353%128≠103 ∧
    ¬Base0K1FirstCut.Retired 34353 ∧ ¬Base0K1Q0.Removed 34353 ∧
    ¬Base0K1Q3.Removed 34353 ∧ ¬Base0K1Q6.Removed 34353 ∧
    ¬Base0K1Direct17.Removed 34353 ∧ ¬Base0K1L15.Removed 34353 ∧
    ¬Base0K1L15Odds.Removed 34353 ∧ ¬Base0K1L15Even24.Removed 34353 ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed 34353 ∧
    ¬Base0K1L15Even12.Removed 34353 ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed 34353 ∧ Removed 34353 := by
  simpa [a] using fresh 0

theorem transfer34353 (rem : Remaining0) : Transfer 34353 := by
  simpa [a] using transferFamily rem 0

end Base0K1Q9
