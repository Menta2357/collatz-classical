import CollatzResidualBase0Rank0K1Q0

namespace Base0K1Q3

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (liftAffine)
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def q (z : Nat) := 3+55340232221128654848*z
def a (z : Nat) := 13617+191255842556220631154688*z
def u (z : Nat) := 1245+17487292477909572255744*z
def Removed (i : Nat) : Prop := ∃ z, i=a z

def Remaining0 : Prop :=
  ∀ i, i%2=1 → Eligible0 i → i%32≠15 → ¬Base0Direct27.Direct i →
    ¬Excluded i → i%128≠103 → ¬Base0K1FirstCut.Retired i →
    ¬Base0K1Q0.Removed i → ¬Removed i → Transfer i

theorem aX (z : Nat) :
    Path (X (a z)) 71 (5690+79766443076872509863361*z) 43
      24850754795117400669289
      "OEEEEEOOEOOEOEOOEOOOOOOOOOOOEOEEOOOOOOEOOOEEOEOEOEOOEOEEOEOOEOOEEEEOOEO" := by
  have book : Path 40853 71 5690 43 24850754795117400669289
      "OEEEEEOOEOOEOEOOEOOOOOOOOOOOEOEEOOOOOOEOOOEEOEOEOEOOEOEEOEOOEOOEEEEOOEO" := by
    unfold Path
    decide +kernel
  rw [show X (a z)=40853+573767527668661893464064*z by unfold X a; omega]
  exact liftAffine (z:=243) book (by decide) (by decide) z

theorem uX (z : Nat) :
    Path (X (u z)) 20 (5690+79766443076872509863361*z) 13 8412389
      "OEOOEEOEOOOOOEOOOOEE" := by
  have book : Path 3737 20 5690 13 8412389 "OEOOEEOEOOOOOEOOOOEE" := by
    unfold Path
    decide +kernel
  rw [show X (u z)=3737+52461877433728716767232*z by unfold X u; omega]
  exact liftAffine (z:=50031545098999707) book (by decide) (by decide) z

theorem aY (z : Nat) :
    Path (Y (a z)) 66 (749+10504222956625186484064*z) 36
      79799833468476831377
      "OOOOOOEEEOEOOEOOEEOEOEEOEOOEOOEEOOOOEEEOEEOOOOOOEOEOEOOEEEOEEEEOEO" := by
  have book : Path 367679 66 749 36 79799833468476831377
      "OOOOOOEEEOEOOEOOEEOEOEEOEOOEOOEEOOOOEEEOEEOOOOOOEOEOEOOEEEOEEEEOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a z)=367679+5163907749017957041176576*z by unfold Y a; omega]
  exact liftAffine (z:=69984) book (by decide) (by decide) z

theorem uY (z : Nat) :
    Path (Y (u z)) 15 (749+10504222956625186484064*z) 6 23317
      "OOEEEEEOEEOOOEE" := by
  have book : Path 33635 15 749 6 23317 "OOEEEEEOEEOOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u z)=33635+472156896903558450905088*z by unfold Y u; omega]
  exact liftAffine (z:=14409084988511915616) book (by decide) (by decide) z

theorem price (z : Nat) : u z < a z := by unfold u a; omega

theorem q_phase (z : Nat) : q z%196608=3 := by unfold q; omega
theorem u_phase (z : Nat) : u z%32=29 := by unfold u; omega

theorem a_old_index (z : Nat) : a z=Base0K1FirstCut.a (q z) := by
  unfold a q Base0K1FirstCut.a
  omega

theorem uNeighborMod (z c : Nat) (entry : u z=4*c+1) :
    (81*c+25)%1024=640 := by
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
  · rintro (⟨c,_,_,entry,_,_⟩ | ⟨c,k,d,entry,book,phase⟩)
    · unfold u at entry
      omega
    · have modular := uNeighborMod z c entry
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at book phase
        omega
      | succ k =>
        cases k with
        | zero =>
          change 81*c+25=128*d at book
          change (3*d)%8=1 at phase
          omega
        | succ h =>
          have pow : 4^(h+1+1)=16*4^h := by
            rw [Nat.pow_succ,Nat.pow_succ,show (16:Nat)=4*4 by decide]
            ac_rfl
          have multiple : 81*c+25=512*(4^h*d) := by
            calc
              81*c+25 = 32*4^(h+1+1)*d := book
              _ = 512*(4^h*d) := by
                rw [pow,show (512:Nat)=32*16 by decide]
                ac_rfl
          omega

theorem removed_phase {i : Nat} (hit : Removed i) : i%32=17 := by
  rcases hit with ⟨z,rfl⟩
  unfold a
  omega

theorem fresh (z : Nat) :
    a z%2=1 ∧ Eligible0 (a z) ∧ a z%32≠15 ∧
    ¬Base0Direct27.Direct (a z) ∧ ¬Excluded (a z) ∧
    a z%128≠103 ∧ ¬Base0K1FirstCut.Retired (a z) ∧
    ¬Base0K1Q0.Removed (a z) ∧ Removed (a z) := by
  refine ⟨by unfold a; omega, ?_, by unfold a; omega, ?_, ?_,
    by unfold a; omega, ?_, ?_, ⟨z,rfl⟩⟩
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

theorem source_transfer (rem : Remaining0) (z : Nat) : Transfer (u z) := by
  by_cases direct : Base0Direct27.Direct (u z)
  · exact Base0Direct27.transfer _ direct
  · refine rem (u z) (by unfold u; omega) (uEligible z)
      (by unfold u; omega) direct ?_ (by unfold u; omega) ?_ ?_ ?_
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

theorem restore (rem : Remaining0) : CollatzResidualBase0Rank0K1Q0.Remaining0 := by
  intro i odd eligible no15 noDirect outside no103 noOld noQ0
  by_cases removed : Removed i
  · obtain ⟨z,eq⟩ := removed
    rw [eq]
    exact transferFamily rem z
  · exact rem i odd eligible no15 noDirect outside no103 noOld noQ0 removed

end Base0K1Q3
