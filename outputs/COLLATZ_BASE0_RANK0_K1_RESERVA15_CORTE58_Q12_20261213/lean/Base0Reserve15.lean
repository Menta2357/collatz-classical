import CollatzResidualBase0Rank0K1Q9

namespace Base0Reserve15

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def q (j : Nat) := 21305+32768*j
theorem reserve15_iff (v : Nat) :
    32768 ∣ 687+729*v ↔ ∃ j, v=q j := by
  constructor
  · rintro ⟨k,h⟩
    have phase : v%32768=21305 := by omega
    refine ⟨v/32768, ?_⟩
    unfold q
    omega
  · rintro ⟨j,rfl⟩
    refine ⟨474+729*j, ?_⟩
    unfold q
    omega
def a (j : Nat) := 73633329+113246208*j
def b1 (j : Nat) := 12272221+18874368*j
def b2 (j : Nat) := 55224997+84934656*j
def b3 (j : Nat) := 44229883+68024448*j
def Removed (i : Nat) : Prop := ∃ j, i=a j

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Base0K1Q3.Removed i → ¬Base0K1Q6.Removed i →
    ¬Base0K1Direct17.Removed i → ¬Base0K1L15.Removed i →
    ¬Base0K1L15Odds.Removed i → ¬Base0K1L15Even24.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed i →
    ¬Base0K1L15Even12.Removed i →
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed i →
    ¬Base0K1Q9.Removed i → ¬Removed i → Transfer i

theorem aX (j : Nat) :
    Path (X (a j)) 7 (15532031+23887872*j) 2 67 "OEEEEEO" := by
  have book : Path 220899989 7 15532031 2 67 "OEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a j)=220899989+339738624*j by unfold X a; omega]
  exact liftAffine (z:=2654208) book (by decide) (by decide) j

theorem b1X (j : Nat) :
    Path (X (b1 j)) 6 (15532031+23887872*j) 3 29 "OEOOEE" := by
  have book : Path 36816665 6 15532031 3 29 "OEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b1 j)=36816665+56623104*j by unfold X b1; omega]
  exact liftAffine (z:=884736) book (by decide) (by decide) j

theorem b1Y (j : Nat) :
    Path (Y (b1 j)) 4 (186384368+286654464*j) 2 5 "OOEE" := by
  have book : Path 331349987 4 186384368 2 5 "OOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b1 j)=331349987+509607936*j by unfold Y b1; omega]
  exact liftAffine (z:=31850496) book (by decide) (by decide) j

theorem b2X (j : Nat) :
    Path (X (b2 j)) 3 (186384368+286654464*j) 2 7 "OEO" := by
  have book : Path 165674993 3 186384368 2 7 "OEO" := by
    unfold Path
    decide +kernel
  rw [show X (b2 j)=165674993+254803968*j by unfold X b2; omega]
  exact liftAffine (z:=31850496) book (by decide) (by decide) j

theorem b2Y (j : Nat) :
    Path (Y (b2 j)) 20 (83967671+129140163*j) 10 513485
      "OOEOOEOEOOEEEOEEOOEE" := by
  have book : Path 1491074939 20 83967671 10 513485
      "OOEOOEOEOOEEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (b2 j)=1491074939+2293235712*j by unfold Y b2; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) j

theorem b3X (j : Nat) :
    Path (X (b3 j)) 7 (83967671+129140163*j) 4 157 "OOEEOEO" := by
  have book : Path 132689651 7 83967671 4 157 "OOEEOEO" := by
    unfold Path
    decide +kernel
  rw [show X (b3 j)=132689651+204073344*j by unfold X b3; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) j

theorem aY (j : Nat) :
    Path (Y (a j)) 15 (Y (b3 j)) 9 30499 "OOOOOOEEOEEOOEE" := by
  have book : Path 1988099903 15 1194206861 9 30499 "OOOOOOEEOEEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (a j)=1988099903+3057647616*j by unfold Y a; omega,
      show Y (b3 j)=1194206861+1836660096*j by unfold Y b3; omega]
  exact liftAffine (z:=93312) book (by decide) (by decide) j

theorem b3YZero (j : Nat) :
    Path (Y (b3 j)) 0 (Y (b3 j)) 0 0 "" := by
  have book : Path 1194206861 0 1194206861 0 0 "" := by
    unfold Path
    decide +kernel
  rw [show Y (b3 j)=1194206861+1836660096*j by unfold Y b3; omega]
  exact liftAffine (z:=1836660096) book (by decide) (by decide) j

theorem price1 (j : Nat) : b1 j<a j := by unfold a b1; omega
theorem price2 (j : Nat) : b2 j<a j := by unfold a b2; omega
theorem price3 (j : Nat) : b3 j<a j := by unfold a b3; omega
theorem aIndex (j : Nat) : a j=Base0K1FirstCut.a (q j) := by
  unfold a q Base0K1FirstCut.a
  omega

theorem b1Phase (j : Nat) : b1 j%128=93 := by unfold b1; omega
theorem b2Phase (j : Nat) : b2 j%128=37 := by unfold b2; omega
theorem b3Phase (j : Nat) : b3 j%128=123 := by unfold b3; omega

theorem b1NeighborBook (j c : Nat) (entry : b1 j=4*c+1) :
    81*c+25=32*(7766015+11943936*j) := by
  unfold b1 at entry
  omega

theorem b1Eligible (j : Nat) : Eligible0 (b1 j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold b1 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold b1 at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,phase⟩)
    · unfold b1 at entry
      omega
    · have numeric := b1NeighborBook j c entry
      rw [Nat.mul_assoc] at book
      have eqC : 4^k*d=7766015+11943936*j := by omega
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at eqC phase
        omega
      | succ k =>
        rw [Nat.pow_succ] at eqC
        have rearrange : 4^k*4*d=4*(4^k*d) := by ac_rfl
        rw [rearrange] at eqC
        omega

theorem b2NeighborMod (j c : Nat) (entry : b2 j=4*c+1) :
    (81*c+25)%32=18 := by
  unfold b2 at entry
  omega

theorem b2Eligible (j : Nat) : Eligible0 (b2 j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold b2 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold b2 at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · unfold b2 at entry
      omega
    · have modular := b2NeighborMod j c entry
      rw [Nat.mul_assoc] at book
      omega

theorem b3Eligible (j : Nat) : Eligible0 (b3 j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m,hm⟩
    unfold b3 at hm
    omega
  · rintro ⟨m,hm⟩
    unfold b3 at hm
    omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,_,_⟩)
    · unfold b3 at entry
      omega
    · unfold b3 at entry
      omega

private theorem sourceNotHigh {i q' : Nat} (eq : i=Base0K1L15.a q')
    (phase : i%32≠17) : False := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
  omega

theorem removedPhase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨j,rfl⟩
  unfold a
  omega

theorem sourceTransfer (rem : Remaining0) (i : Nat)
    (phase : i%128=93 ∨ i%128=37 ∨ i%128=123)
    (eligible : Eligible0 i) : Transfer i := by
  have odd : i%2=1 := by omega
  have no15 : i%32≠15 := by omega
  have no17 : i%32≠17 := by omega
  have no103 : i%128≠103 := by omega
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer _ direct
  · refine rem i odd eligible no15 direct ?_ no103
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro hit
      have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      omega
    · intro hit
      have ph := Base0K1FirstCut.retired_phase hit
      omega
    · intro hit
      have ph := Base0K1Q0.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1Q3.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1Q6.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1L15.direct17_phase hit
      omega
    · intro hit
      have ph := Base0K1L15.removed_phase hit
      omega
    · intro hit
      have ph := Base0K1L15Odds.removed_phase hit
      omega
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · rintro ⟨q',n,d,t,h,δ,eq,_⟩
      exact sourceNotHigh eq no17
    · intro hit
      have ph := Base0K1Q9.removedPhase hit
      omega
    · intro hit
      have ph := removedPhase hit
      omega

theorem payB1 (rem : Remaining0) (j : Nat) : Transfer (b1 j) :=
  sourceTransfer rem _ (Or.inl (b1Phase j)) (b1Eligible j)

theorem payB2 (rem : Remaining0) (j : Nat) : Transfer (b2 j) :=
  sourceTransfer rem _ (Or.inr (Or.inl (b2Phase j))) (b2Eligible j)

theorem payB3 (rem : Remaining0) (j : Nat) : Transfer (b3 j) :=
  sourceTransfer rem _ (Or.inr (Or.inr (b3Phase j))) (b3Eligible j)

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem transferFamily (rem : Remaining0) (j : Nat) : Transfer (a j) := by
  intro hx
  have h1x : Converges (X (b1 j)) :=
    (pathConv (b1X j)).mpr ((pathConv (aX j)).mp hx)
  have h1y : Converges (Y (b1 j)) := (payB1 rem j) h1x
  have h2x : Converges (X (b2 j)) :=
    (pathConv (b2X j)).mpr ((pathConv (b1Y j)).mp h1y)
  have h2y : Converges (Y (b2 j)) := (payB2 rem j) h2x
  have h3x : Converges (X (b3 j)) :=
    (pathConv (b3X j)).mpr ((pathConv (b2Y j)).mp h2y)
  have h3y : Converges (Y (b3 j)) := (payB3 rem j) h3x
  exact (pathConv (aY j)).mpr ((pathConv (b3YZero j)).mp h3y)

theorem restore (rem : Remaining0) : Base0K1Q9.Remaining0 := by
  intro i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
    noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9
  by_cases hit : Removed i
  · rcases hit with ⟨j,rfl⟩
    exact transferFamily rem j
  · exact rem i odd eligible no15 noDirect no45 no103 noOld noQ0 noQ3 noQ6
      noDirect17 noL15 noOdds no24 noAdaptive no12 noExit noQ9 hit

private theorem noHigh (q' n d : Nat)
    (eq : a 2=Base0K1L15.a q')
    (entry : 687+729*q'=2^(18+n)*d) : False := by
  have same : q'=q 2 := by
    unfold a Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a at eq
    unfold q
    omega
  have ph := Base0K1Direct17.qPhase2 entry
  rw [same] at ph
  unfold q at ph
  omega

theorem fresh2 :
    a 2%2=1 ∧ Eligible0 (a 2) ∧ a 2%32≠15 ∧
    ¬Base0Direct27.Direct (a 2) ∧ ¬Excluded (a 2) ∧ a 2%128≠103 ∧
    ¬Base0K1FirstCut.Retired (a 2) ∧ ¬Base0K1Q0.Removed (a 2) ∧
    ¬Base0K1Q3.Removed (a 2) ∧ ¬Base0K1Q6.Removed (a 2) ∧
    ¬Base0K1Direct17.Removed (a 2) ∧ ¬Base0K1L15.Removed (a 2) ∧
    ¬Base0K1L15Odds.Removed (a 2) ∧ ¬Base0K1L15Even24.Removed (a 2) ∧
    ¬CollatzResidualBase0Rank0K1L15Adaptive.Removed (a 2) ∧
    ¬Base0K1L15Even12.Removed (a 2) ∧
    ¬CollatzResidualBase0Rank0K1L15Exit147.Removed (a 2) ∧
    ¬Base0K1Q9.Removed (a 2) ∧ Removed (a 2) := by
  refine ⟨by unfold a; omega, ?_, by unfold a; omega, ?_, ?_,
    by unfold a; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨2,rfl⟩⟩
  · rw [aIndex]
    exact Base0K1FirstCut.aEligible _
  · rw [aIndex]
    exact Base0K1FirstCut.aNotDirect _
  · intro hit
    have ph := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
    unfold a at ph
    omega
  · rintro ⟨q',nonzero,eq⟩
    have same : q'=q 2 := by
      rw [aIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    rw [same] at nonzero
    have three : (q 2)%3=0 := by unfold q; decide
    exact nonzero three
  · rintro ⟨z,eq⟩
    have same : q 2=196608*z := by
      rw [aIndex] at eq
      unfold Base0K1Q0.a Base0K1FirstCut.a at eq
      omega
    unfold q at same
    omega
  · rintro ⟨z,eq⟩
    have same : q 2=Base0K1Q3.q z := by
      rw [aIndex,Base0K1Q3.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q3.q_phase z
    unfold q at same
    omega
  · rintro ⟨z,eq⟩
    have same : q 2=Base0K1Q6.q z := by
      rw [aIndex,Base0K1Q6.a_old_index] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q6.q_phase z
    unfold q at same
    omega
  · rintro ⟨q',n,d,M,eq,good⟩
    exact noHigh q' n d eq good.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨q',n,d,t,h,δ,eq,good⟩
    exact noHigh q' n d eq good.1.2.2.1
  · rintro ⟨z,eq⟩
    have same : q 2=Base0K1Q9.q z := by
      rw [aIndex,Base0K1Q9.aOldIndex] at eq
      unfold Base0K1FirstCut.a at eq
      omega
    have ph := Base0K1Q9.qPhase z
    unfold q at same
    omega

theorem transfer300125745 (rem : Remaining0) : Transfer 300125745 := by
  simpa [a] using transferFamily rem 2

end Base0Reserve15
