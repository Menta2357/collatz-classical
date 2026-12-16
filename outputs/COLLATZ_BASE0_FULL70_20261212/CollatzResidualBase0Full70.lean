import CollatzResidualBase0Three70

namespace CollatzResidualBase0Full70

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0W768Complete (Removed support32 liftAffine)
open CollatzResidualBase0Inversion95 (Nexo Monks)
open Base0Variable620 (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (j : Nat) := 70 + 96*j
def u1 (j : Nat) := 2274 + 3072*j
def u2 (j : Nat) := 4546 + 6144*j
def u3 (j : Nat) := 18154 + 24576*j
def u4 (j : Nat) := 91908 + 124416*j
def u5 (j : Nat) := 9076 + 12288*j
def u6 (j : Nat) := 424 + 576*j

def terminal0 (j : Nat) := 20 + 27*j
def terminal1 (j : Nat) := 14579 + 19683*j
def terminal2 (j : Nat) := 1619 + 2187*j
def terminal3 (j : Nat) := 43621 + 59049*j
def terminal4 (j : Nat) := 43622 + 59049*j
def terminal5 (j : Nat) := 539 + 729*j
def terminal6 (j : Nat) := 1613 + 2187*j

theorem aX (j : Nat) :
    Path (X (a j)) 5 (terminal0 j) 1 4 "EEOEE" := by
  have book : Path 212 5 20 1 4 "EEOEE" := by
    unfold Path
    decide +kernel
  rw [show X (a j) = 212+288*j by unfold X a; omega,
      show terminal0 j = 20+27*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem aY (j : Nat) :
    Path (Y (a j)) 5 (terminal6 j) 3 46 "EOOEO" := by
  have book : Path 1910 5 1613 3 46 "EOOEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a j) = 1910+2592*j by unfold Y a; omega,
      show terminal6 j = 1613+2187*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u1X (j : Nat) :
    Path (X (u1 j)) 10 (terminal0 j) 1 8 "EEEOEEEEEE" := by
  have book : Path 6824 10 20 1 8 "EEEOEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (u1 j) = 6824+9216*j by unfold X u1; omega,
      show terminal0 j = 20+27*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem u1Y (j : Nat) :
    Path (Y (u1 j)) 10 (terminal1 j) 5 4322 "EOEEEEOOOO" := by
  have book : Path 61418 10 14579 5 4322 "EOEEEEOOOO" := by
    unfold Path
    decide +kernel
  rw [show Y (u1 j) = 61418+82944*j by unfold Y u1; omega,
      show terminal1 j = 14579+19683*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u2X (j : Nat) :
    Path (X (u2 j)) 11 (terminal1 j) 7 27112 "EEEOEOOOOOO" := by
  have book : Path 13640 11 14579 7 27112 "EEEOEOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (u2 j) = 13640+18432*j by unfold X u2; omega,
      show terminal1 j = 14579+19683*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem u2Y (j : Nat) :
    Path (Y (u2 j)) 11 (terminal2 j) 3 1138 "EOEEEOEEEEO" := by
  have book : Path 122762 11 1619 3 1138 "EOEEEOEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u2 j) = 122762+165888*j by unfold Y u2; omega,
      show terminal2 j = 1619+2187*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u3X (j : Nat) :
    Path (X (u3 j)) 13 (terminal2 j) 5 28096 "EEEEEEOOEEOOO" := by
  have book : Path 54464 13 1619 5 28096 "EEEEEEOOEEOOO" := by
    unfold Path
    decide +kernel
  rw [show X (u3 j) = 54464+73728*j by unfold X u3; omega,
      show terminal2 j = 1619+2187*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem u3Y (j : Nat) :
    Path (Y (u3 j)) 13 (terminal3 j) 6 3470 "EOEOEOOOEOEEE" := by
  have book : Path 490178 13 43621 6 3470 "EOEOEOOOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u3 j) = 490178+663552*j by unfold Y u3; omega,
      show terminal3 j = 43621+59049*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u4X (j : Nat) :
    Path (X (u4 j)) 9 (terminal3 j) 4 146 "EOOOEOEEE" := by
  have book : Path 275726 9 43621 4 146 "EOOOEOEEE" := by
    unfold Path
    decide +kernel
  rw [show X (u4 j) = 275726+373248*j by unfold X u4; omega,
      show terminal3 j = 43621+59049*j by rfl]
  exact liftAffine (z:=729) book (by decide) (by decide) j

theorem u4Y (j : Nat) :
    Path (Y (u4 j)) 9 (terminal4 j) 2 640 "EEEEEEEOO" := by
  have book : Path 2481536 9 43622 2 640 "EEEEEEEOO" := by
    unfold Path
    decide +kernel
  rw [show Y (u4 j) = 2481536+3359232*j by unfold Y u4; omega,
      show terminal4 j = 43622+59049*j by rfl]
  exact liftAffine (z:=6561) book (by decide) (by decide) j

theorem u5X (j : Nat) :
    Path (X (u5 j)) 12 (terminal4 j) 8 19682 "EOOOOEOEOEOO" := by
  have book : Path 27230 12 43622 8 19682 "EOOOOEOEOEOO" := by
    unfold Path
    decide +kernel
  rw [show X (u5 j) = 27230+36864*j by unfold X u5; omega,
      show terminal4 j = 43622+59049*j by rfl]
  exact liftAffine (z:=9) book (by decide) (by decide) j

theorem u5Y (j : Nat) :
    Path (Y (u5 j)) 12 (terminal5 j) 2 2096 "EEEEOEEEEEEO" := by
  have book : Path 245072 12 539 2 2096 "EEEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (u5 j) = 245072+331776*j by unfold Y u5; omega,
      show terminal5 j = 539+729*j by rfl]
  exact liftAffine (z:=81) book (by decide) (by decide) j

theorem u6X (j : Nat) :
    Path (X (u6 j)) 6 (terminal5 j) 3 98 "EOEEOO" := by
  have book : Path 1274 6 539 3 98 "EOEEOO" := by
    unfold Path
    decide +kernel
  rw [show X (u6 j) = 1274+1728*j by unfold X u6; omega,
      show terminal5 j = 539+729*j by rfl]
  exact liftAffine (z:=27) book (by decide) (by decide) j

theorem u6Y (j : Nat) :
    Path (Y (u6 j)) 6 (terminal6 j) 2 20 "EEOOEE" := by
  have book : Path 11468 6 1613 2 20 "EEOOEE" := by
    unfold Path
    decide +kernel
  rw [show Y (u6 j) = 11468+15552*j by unfold Y u6; omega,
      show terminal6 j = 1613+2187*j by rfl]
  exact liftAffine (z:=243) book (by decide) (by decide) j

def Remaining0 : Prop :=
  ∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
    ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
    ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → Transfer i

private theorem neighbor_two {i : Nat} (two : i%4=2) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega

private theorem neighbor_odd_book {i b : Nat} (eq : i=4*b) (odd : (9*b+1)%2=1) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨c,k,d,h,book,_⟩ | ⟨c,_,_,h,_,_⟩)
  · have same : c=b := by omega
    subst c
    have even : 9*b+1 = 2*(4^k*d) := by simpa [Nat.mul_assoc] using book
    omega
  · omega

private theorem neighbor_even_book {i b core : Nat} (eq : i=4*b)
    (value : 9*b+1=2*core) (odd : core%2=1) (phase : core%8≠1) :
    ¬Fusion701Pruned.NeighborGuard i := by
  rintro (⟨c,k,d,h,book,guard⟩ | ⟨c,_,_,h,_,_⟩)
  · have same : c=b := by omega
    subst c
    cases k with
    | zero =>
      simp at book guard
      omega
    | succ k =>
      have multiple : 9*b+1 = 8*(4^k*d) := by
        calc
          9*b+1 = 2*4^(k+1)*d := book
          _ = 2*(4^k*4)*d := by rw [Nat.pow_succ]
          _ = (2*4)*(4^k*d) := by ac_rfl
          _ = 8*(4^k*d) := rfl
      omega
  · omega

private theorem exterior (rem : Remaining0) {i : Nat}
    (low : LowRank i) (eligible : Eligible0 i)
    (no6 : i%32≠6) (no15 : i%32≠15) (no28 : i%32≠28)
    (no84 : i%128≠84) : Transfer i := by
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  · refine rem i low eligible (fun hit => no28 (support32 hit)) no15 direct
      (fun hit => no84 (CollatzResidualBase0Six84.nexo_in_phase84 hit))
      (fun hit => no84 (CollatzResidualBase0Six84.monks_in_phase84 hit))
      ?_ no84 no6
    rintro ⟨j,rfl⟩
    exact no6 (by omega)

theorem u1_admitted (j : Nat) : LowRank (u1 j) ∧ Eligible0 (u1 j) := by
  unfold u1
  refine ⟨⟨2, 569+768*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_two (by omega)

theorem u2_admitted (j : Nat) : LowRank (u2 j) ∧ Eligible0 (u2 j) := by
  unfold u2
  refine ⟨⟨2, 1137+1536*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_two (by omega)

theorem u3_admitted (j : Nat) : LowRank (u3 j) ∧ Eligible0 (u3 j) := by
  unfold u3
  refine ⟨⟨2, 4539+6144*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_two (by omega)

theorem u4_admitted (j : Nat) : LowRank (u4 j) ∧ Eligible0 (u4 j) := by
  unfold u4
  refine ⟨⟨1, 45955+62208*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_even_book (b:=22977+31104*j)
      (core:=103397+139968*j) (by omega) (by omega)
      (by omega) (by omega)

theorem u5_admitted (j : Nat) : LowRank (u5 j) ∧ Eligible0 (u5 j) := by
  unfold u5
  refine ⟨⟨1, 4539+6144*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_even_book (b:=2269+3072*j)
      (core:=10211+13824*j) (by omega) (by omega)
      (by omega) (by omega)

theorem u6_admitted (j : Nat) : LowRank (u6 j) ∧ Eligible0 (u6 j) := by
  unfold u6
  refine ⟨⟨1, 213+288*j, by decide, by omega, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    omega
  · rintro ⟨m, hm⟩
    omega
  · exact neighbor_odd_book (b:=106+144*j) (by omega) (by omega)

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y := by
  have reached := (converges_shift x k).mpr hx
  rw [left.1] at reached
  exact (converges_shift y l).mp (by rwa [right.1])

theorem transferFamily (rem : Remaining0) (j : Nat) : Transfer (a j) := by
  have p1 : Transfer (u1 j) :=
    exterior rem (u1_admitted j).1 (u1_admitted j).2
      (by unfold u1; omega) (by unfold u1; omega)
      (by unfold u1; omega) (by unfold u1; omega)
  have p2 : Transfer (u2 j) :=
    exterior rem (u2_admitted j).1 (u2_admitted j).2
      (by unfold u2; omega) (by unfold u2; omega)
      (by unfold u2; omega) (by unfold u2; omega)
  have p3 : Transfer (u3 j) :=
    exterior rem (u3_admitted j).1 (u3_admitted j).2
      (by unfold u3; omega) (by unfold u3; omega)
      (by unfold u3; omega) (by unfold u3; omega)
  have p4 : Transfer (u4 j) :=
    exterior rem (u4_admitted j).1 (u4_admitted j).2
      (by unfold u4; omega) (by unfold u4; omega)
      (by unfold u4; omega) (by unfold u4; omega)
  have p5 : Transfer (u5 j) :=
    exterior rem (u5_admitted j).1 (u5_admitted j).2
      (by unfold u5; omega) (by unfold u5; omega)
      (by unfold u5; omega) (by unfold u5; omega)
  have p6 : Transfer (u6 j) :=
    exterior rem (u6_admitted j).1 (u6_admitted j).2
      (by unfold u6; omega) (by unfold u6; omega)
      (by unfold u6; omega) (by unfold u6; omega)
  intro hx
  have h1 := p1 (transport (aX j) (u1X j) hx)
  have h2 := p2 (transport (u1Y j) (u2X j) h1)
  have h3 := p3 (transport (u2Y j) (u3X j) h2)
  have h4 := p4 (transport (u3Y j) (u4X j) h3)
  have h5 := p5 (transport (u4Y j) (u5X j) h4)
  have h6 := p6 (transport (u5Y j) (u6X j) h5)
  exact transport (u6Y j) (aY j) h6

theorem phase6_split {i : Nat} (eligible : Eligible0 i) (phase : i%32=6) :
    (∃ j, i=6+96*j) ∨ (∃ j, i=70+96*j) := by
  have not38 : i%96≠38 := by
    intro hit
    exact eligible.1 ⟨(i+1)/3, by omega⟩
  by_cases first : i%96=6
  · exact Or.inl ⟨i/96, by omega⟩
  · exact Or.inr ⟨i/96, by omega⟩

theorem restoreSix84 (rem : Remaining0) : CollatzResidualBase0Six84.Remaining0 := by
  intro i low eligible outside no15 noDirect noNexo noMonks noSix no84
  by_cases phase : i%32=6
  · rcases phase6_split eligible phase with old | ⟨j,rfl⟩
    · exact (noSix old).elim
    · exact transferFamily rem j
  · exact rem i low eligible outside no15 noDirect noNexo noMonks noSix no84 phase

theorem restoreOutside70 (rem : Remaining0) : Base0SeventyThree.Outside70 :=
  (CollatzResidualBase0Three70.remaining_iff.mp (restoreSix84 rem))

theorem remaining_iff : CollatzResidualBase0Three70.Remaining0 ↔ Remaining0 := by
  constructor
  · intro old i low eligible outside no15 noDirect noNexo noMonks noSix no84 _
    exact (CollatzResidualBase0Three70.restore old)
      i low eligible outside no15 noDirect noNexo noMonks noSix no84
  · exact restoreOutside70

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Three70.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → Transfer i) :=
  convergence_iff_remaining

end CollatzResidualBase0Full70
