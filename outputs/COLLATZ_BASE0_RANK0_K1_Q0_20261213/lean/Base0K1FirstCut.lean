import CollatzResidualBase0Rank0Phase103

namespace Base0K1FirstCut

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def a (q : Nat) := 3249+3456*q
def b (q : Nat) := 1925+2048*q
def Retired (i : Nat) : Prop := ∃ q, q%3≠0 ∧ i=a q

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Retired i → Transfer i

theorem aX (q : Nat) :
    Path (X (a q)) 7 (686+729*q) 2 67 "OEEEEEO" := by
  have book : Path 9749 7 686 2 67 "OEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show X (a q)=9749+10368*q by unfold X a; omega]
  exact liftAffine (z:=81) book (by decide) (by decide) q

theorem bX (q : Nat) :
    Path (X (b q)) 11 (686+729*q) 5 1117 "OEOEEOEOOEE" := by
  have book : Path 5777 11 686 5 1117 "OEOEEOEOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (b q)=5777+6144*q by unfold X b; omega]
  exact liftAffine (z:=3) book (by decide) (by decide) q

theorem bY (q : Nat) :
    Path (Y (b q)) 4 (Y (a q)) 3 23 "OOEO" := by
  have book : Path 51995 4 87743 3 23 "OOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (b q)=51995+55296*q by unfold Y b; omega,
      show Y (a q)=87743+93312*q by unfold Y a; omega]
  exact liftAffine (z:=3456) book (by decide) (by decide) q

theorem price (q : Nat) : b q < a q := by unfold a b; omega

private theorem eligibleOdd {i : Nat} (three : (i+1)%3≠0)
    (reserve : (i+1)%8192≠0)
    (oneGuard : ∀ c, i=4*c+1 → (81*c+25)%32≠0)
    (odd : i%2=1) : Eligible0 i := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩; omega
  · rintro ⟨m, hm⟩; omega
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,_⟩)
    · omega
    · have blocked := oneGuard c entry
      rw [Nat.mul_assoc] at book
      omega

theorem aEligible (q : Nat) : Eligible0 (a q) := by
  apply eligibleOdd
  · unfold a; omega
  · unfold a; omega
  · intro c eq; unfold a at eq; omega
  · unfold a; omega

theorem bEligible (q : Nat) (nonzero : q%3≠0) : Eligible0 (b q) := by
  apply eligibleOdd
  · unfold b; omega
  · unfold b; omega
  · intro c eq; unfold b at eq; omega
  · unfold b; omega

theorem bBlocked (q : Nat) (zero : q%3=0) : ¬Eligible0 (b q) := by
  intro eligible
  exact eligible.1 ⟨642+2048*(q/3),by unfold b; omega⟩

theorem retired_phase {i : Nat} (hit : Retired i) : i%32=17 := by
  rcases hit with ⟨q,_,rfl⟩
  unfold a
  omega

private theorem noPrefix17 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (phase : i%32=17) : False := by
  cases pre <;> omega

theorem aNotDirect (q : Nat) : ¬Base0Direct27.Direct (a q) := by
  rintro ⟨s,rev,h,c,pre,entry,odd,phase⟩
  exact noPrefix17 pre (by unfold a; omega)

theorem fresh (q : Nat) (nonzero : q%3≠0) :
    a q%2=1 ∧ Eligible0 (a q) ∧ a q%32≠15 ∧
    ¬Base0Direct27.Direct (a q) ∧ ¬Excluded (a q) ∧
    a q%128≠103 ∧ Retired (a q) := by
  refine ⟨by unfold a; omega, aEligible q, by unfold a; omega,
    aNotDirect q, ?_, by unfold a; omega, ⟨q,nonzero,rfl⟩⟩
  intro hit
  have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
  unfold a at old
  omega

theorem source_transfer (rem : Remaining0) (q : Nat) (nonzero : q%3≠0) :
    Transfer (b q) := by
  by_cases direct : Base0Direct27.Direct (b q)
  · exact Base0Direct27.transfer _ direct
  · refine rem (b q) (by unfold b; omega) (bEligible q nonzero)
      (by unfold b; omega) direct ?_ (by unfold b; omega) ?_
    · intro hit
      have old := CollatzResidualBase0Rank0Phase103.excluded_mod64 hit
      unfold b at old
      omega
    · intro hit
      have old := retired_phase hit
      unfold b at old
      omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have h := converges_shift x k
  rw [p.1] at h
  exact h.symm

theorem transferFamily (rem : Remaining0) (q : Nat) (nonzero : q%3≠0) :
    Transfer (a q) := by
  intro hx
  have hbx : Converges (X (b q)) :=
    (pathConv (bX q)).mpr ((pathConv (aX q)).mp hx)
  have hby : Converges (Y (b q)) := (source_transfer rem q nonzero) hbx
  exact (pathConv (bY q)).mp hby

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0Phase103.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103
  by_cases retired : Retired i
  · obtain ⟨q,nonzero,eq⟩ := retired
    rw [eq]
    exact transferFamily rem q nonzero
  · exact rem i odd eligible no15 noDirect outside no103 retired

end Base0K1FirstCut
