import A1563P28Chain114

/-! P28 for 2^112 ∣ d+1, on top of J49. The fifth source is in the
retired 117 sector. Reconstruct only its ten pointwise transfers and
use the eleven physical meetings, without restoring a larger exterior. -/
namespace A1563P28Chain112

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Reserve safe_sources Hit Live)
open A1563P28Chain119 (a c B history normalize phaseC prices)
open Base0Direct27 (oddPrefix)
open A11OrderedRestoration (JointHit)
open A797Prelude (Phase797)
open A1563J49 (Old Family)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Local filters carried by each of the fifteen source indices. -/
def Clean (i : Nat) : Prop :=
  i%2=1 ∧ i%3≠2 ∧ i%2048≠2047 ∧ i%128≠93 ∧ i%32≠15 ∧ i%32≠17 ∧
  i%2048≠45 ∧ i%128≠103 ∧ i%54≠9 ∧ i%256≠205 ∧ i%512≠343 ∧
  i%2048≠443 ∧ i%2048≠797 ∧ i%2048≠1387 ∧ i%2048≠1431 ∧
  i%2048≠1563 ∧ i%2048≠1917

theorem exterior (i : Nat) (h : Clean i) : i%2048 ≠ 1563 := by
  rcases h with ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,n,-⟩
  exact n

theorem eligible (i : Nat) (h : Clean i) : Eligible0 i := by
  rcases h with ⟨odd,ter,res,nb,-⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨j,l,d,e,_,_⟩ | ⟨j,l,d,e,g,_⟩)
    · omega
    · rw [Nat.mul_assoc 32] at g
      have identity : i + 35 + 128*(43*j+13) = 128*(17*(4^l*d)) := by omega
      apply nb
      omega

private theorem nocyl {i : Nat} (h : i%2048≠45) : i%196608≠45 := by omega

theorem pay (E : Reserve) (i : Nat) (h : Clean i) : Transfer i := by
  have el := eligible i h
  rcases h with ⟨odd,-,-,-,n15,n17,n45,n103,n54,n205,n343,n443,n797,n1387,n1431,n1563,n1917⟩
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have prior := A7971387.priorNo54 i odd el n15 direct (nocyl n45) n103 n54
    (fun hit => n17 (Base0Corte58Q12.removed58Phase hit))
  apply E i prior fav n443 n205 n343
  · exact fun hit => n1563 (A1563R38.support hit)
  · rintro ((hit | h797) | h1563)
    · rcases hit with h1431 | h1917 | h1387
      · exact n1431 (CollatzResidualBase0Rank0A111431.support h1431)
      · exact n1917 h1917
      · exact n1387 h1387
    · exact n797 h797
    · exact n1563 h1563

private theorem pathConv {x y l o b : Nat} {w : String}
    (p : Path x l y o b w) : Converges x ↔ Converges y := by
  have shift := converges_shift x l
  rw [p.1] at shift
  exact shift.symm

private theorem edge {i p q l j o r b e : Nat} {w z : String}
    (px : Path (X i) l p o b w) (py : Path (Y i) j q r e z)
    (tr : Transfer i) : Converges p → Converges q :=
  fun hp => (pathConv py).mp (tr ((pathConv px).mpr hp))

private theorem meet {x y m k l o p b c : Nat} {s t : String}
    (lft : Path x k m o b s) (rgt : Path y l m p c t) :
    Converges x ↔ Converges y :=
  (pathConv lft).trans (pathConv rgt).symm

/-- At exponent N use w = 3^(N-23)*k. -/
def u1 (w : Nat) := 104485552128*w - 3513
def u2 (w : Nat) := 29386561536*w - 989
def u3 (w : Nat) := 13060694016*w - 441
def u4 (w : Nat) := 13759414272*w - 467
def u5 (w : Nat) := 1289945088*w - 45
def u6 (w : Nat) := 120932352*w - 5
def J (w : Nat) := 497664*w - 1

open CollatzResidualBase0Rank0Phase117 (a15 u15_1 u15_2 u15_3 u15_4 u15_5 u15_6 u15_7 u15_8 u15_9 u15_10 r15_0L r15_0R r15_1L r15_1R r15_2L r15_2R r15_3L r15_3R r15_4L r15_4R r15_5L r15_5R r15_6L r15_6R r15_7L r15_7R r15_8L r15_8R r15_9L r15_9R r15_10L r15_10R)

theorem fifthIndex (w : Nat) (hw : 0 < w) :
    u5 w = a15 (J w) ∧ u5 w % 54 = 9 ∧ u5 w % 2048 = 2003 := by
  unfold u5 a15 J
  omega

theorem ordinarySources (w : Nat) (hw : 0 < w) :
    Clean (u1 w) ∧
    Clean (u2 w) ∧
    Clean (u3 w) ∧
    Clean (u4 w) ∧
    Clean (u6 w) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Clean u1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u3
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u4
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u6
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem sectorLeaves (w : Nat) :
    Clean (u15_1 (J w)) ∧
    Clean (u15_2 (J w)) ∧
    Clean (u15_3 (J w)) ∧
    Clean (u15_4 (J w)) ∧
    Clean (u15_5 (J w)) ∧
    Clean (u15_6 (J w)) ∧
    Clean (u15_7 (J w)) ∧
    Clean (u15_8 (J w)) ∧
    Clean (u15_9 (J w)) ∧
    Clean (u15_10 (J w)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Clean u15_1 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_2 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_3 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_4 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_5 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_6 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_7 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_8 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_9 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u15_10 J
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The order of the ten source calls is fixed by the eleven meetings.
The only assumption on convergence comes from the incoming X arm. -/
theorem fifth (E : Reserve) (w : Nat) (hw : 0 < w) : Transfer (u5 w) := by
  rw [(fifthIndex w hw).1]
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := sectorLeaves w
  intro h0
  have h1 := pay E _ p1 ((meet (r15_0L (J w)) (r15_0R (J w))).mp h0)
  have h2 := pay E _ p2 ((meet (r15_1L (J w)) (r15_1R (J w))).mp h1)
  have h3 := pay E _ p3 ((meet (r15_2L (J w)) (r15_2R (J w))).mp h2)
  have h4 := pay E _ p4 ((meet (r15_3L (J w)) (r15_3R (J w))).mp h3)
  have h5 := pay E _ p5 ((meet (r15_4L (J w)) (r15_4R (J w))).mp h4)
  have h6 := pay E _ p6 ((meet (r15_5L (J w)) (r15_5R (J w))).mp h5)
  have h7 := pay E _ p7 ((meet (r15_6L (J w)) (r15_6R (J w))).mp h6)
  have h8 := pay E _ p8 ((meet (r15_7L (J w)) (r15_7R (J w))).mp h7)
  have h9 := pay E _ p9 ((meet (r15_8L (J w)) (r15_8R (J w))).mp h8)
  have h10 := pay E _ p10 ((meet (r15_9L (J w)) (r15_9R (J w))).mp h9)
  exact (meet (r15_10L (J w)) (r15_10R (J w))).mp h10

theorem leg1X (w : Nat) (hw : 0 < w) :
    Path (X (u1 w)) 16 (3^23*w - 3160) 9 306011 "OOOEEEOOEEEEOOOO" := by
  have base : Path 313456645847 16 94143175667 9 306011 "OOOEEEOOEEEEOOOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u1 (j+1)) = 313456645847+313456656384*j by unfold X u1; omega,
      show 3^23*(j+1) - 3160 = 94143175667+94143178827*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem leg1Y (w : Nat) (hw : 0 < w) :
    Path (Y (u1 w)) 16 (3^23*w - 3164) 7 39493 "OEOEEOEOEEOOEEOE" := by
  have base : Path 2821109812625 16 94143175663 7 39493 "OEOEEOEOEEOOEEOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u1 (j+1)) = 2821109812625+2821109907456*j by unfold Y u1; omega,
      show 3^23*(j+1) - 3164 = 94143175663+94143178827*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=43046721) base (by decide) (by decide) j

theorem leg2X (w : Nat) (hw : 0 < w) :
    Path (X (u2 w)) 11 (3^23*w - 3164) 7 4583 "OOEOEOOEOOE" := by
  have base : Path 88159681643 11 94143175663 7 4583 "OOEOEOOEOOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u2 (j+1)) = 88159681643+88159684608*j by unfold X u2; omega,
      show 3^23*(j+1) - 3164 = 94143175663+94143178827*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=43046721) base (by decide) (by decide) j

theorem leg2Y (w : Nat) (hw : 0 < w) :
    Path (Y (u2 w)) 11 (3^22*w - 1054) 4 2731 "OEEEOEEEEOO" := by
  have base : Path 793437134789 11 31381058555 4 2731 "OEEEOEEEEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u2 (j+1)) = 793437134789+793437161472*j by unfold Y u2; omega,
      show 3^22*(j+1) - 1054 = 31381058555+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=387420489) base (by decide) (by decide) j

theorem leg3X (w : Nat) (hw : 0 < w) :
    Path (X (u3 w)) 13 (3^22*w - 1054) 8 32713 "OOOEEEOOEEOOO" := by
  have base : Path 39182080727 13 31381058555 8 32713 "OOOEEEOOEEOOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u3 (j+1)) = 39182080727+39182082048*j by unfold X u3; omega,
      show 3^22*(j+1) - 1054 = 31381058555+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem leg3Y (w : Nat) (hw : 0 < w) :
    Path (Y (u3 w)) 13 (3^21*w - 352) 5 4957 "OEOEEOEOEEEEO" := by
  have base : Path 352638726545 13 10460352851 5 4957 "OEOEEOEOEEEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u3 (j+1)) = 352638726545+352638738432*j by unfold Y u3; omega,
      show 3^21*(j+1) - 352 = 10460352851+10460353203*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=43046721) base (by decide) (by decide) j

theorem leg4X (w : Nat) (hw : 0 < w) :
    Path (X (u4 w)) 21 (3^21*w - 352) 12 5288455 "OEOOOEOOOEEEEOOEOEEOO" := by
  have base : Path 41278241417 21 10460352851 12 5288455 "OEOOOEOOOEEEEOOEOEEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u4 (j+1)) = 41278241417+41278242816*j by unfold X u4; omega,
      show 3^21*(j+1) - 352 = 10460352851+10460353203*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) j

theorem leg4Y (w : Nat) (hw : 0 < w) :
    Path (Y (u4 w)) 21 (3^18*w - 13) 7 269167 "OOEEOOOEEEOEEEEEEEOEE" := by
  have base : Path 371504172755 21 387420476 7 269167 "OOEEOOOEEEOEEEEEEEOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u4 (j+1)) = 371504172755+371504185344*j by unfold Y u4; omega,
      show 3^18*(j+1) - 13 = 387420476+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem leg5X (w : Nat) (hw : 0 < w) :
    Path (X (u5 w)) 16 (3^18*w - 13) 8 20645 "OOEOOEOEOOEEEOEE" := by
  have base : Path 3869835131 16 387420476 8 20645 "OOEOOEOEOOEEEOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u5 (j+1)) = 3869835131+3869835264*j by unfold X u5; omega,
      show 3^18*(j+1) - 13 = 387420476+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) j

theorem leg5Y (w : Nat) (hw : 0 < w) :
    Path (Y (u5 w)) 16 (3^18*w - 10) 6 215795 "OEEEEEEEEOEOOEOO" := by
  have base : Path 34828516181 16 387420479 6 215795 "OEEEEEEEEOEOOEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u5 (j+1)) = 34828516181+34828517376*j by unfold Y u5; omega,
      show 3^18*(j+1) - 10 = 387420479+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) j

theorem leg6X (w : Nat) (hw : 0 < w) :
    Path (X (u6 w)) 11 (3^18*w - 10) 7 7951 "OOEEOEOOEOO" := by
  have base : Path 362797043 11 387420479 7 7951 "OOEEOEOOEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u6 (j+1)) = 362797043+362797056*j by unfold X u6; omega,
      show 3^18*(j+1) - 10 = 387420479+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem leg6Y (w : Nat) (hw : 0 < w) :
    Path (Y (u6 w)) 11 (3^16*w - 1) 3 1057 "OEEOEEEEEEO" := by
  have base : Path 3265173389 11 43046720 3 1057 "OEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u6 (j+1)) = 3265173389+3265173504*j by unfold Y u6; omega,
      show 3^16*(j+1) - 1 = 43046720+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem cut112 (w : Nat) (hw : 0 < w) :
    Path (3^26 * (2^112*w - 1) - 1) 112 (3^78*w - 3160) 52 15545195297063921964326073672684170 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOO" := by
  have base : Path 13198121955249694163289904764910530663727071254 112 16423203268260658146231467800709252129 52 15545195297063921964326073672684170 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show 3^26 * (2^112*(j+1) - 1) - 1 = 13198121955249694163289904764910530663727071254+13198121955249694163289904764910533205592899584*j by simp only [Nat.reducePow]; omega,
      show 3^78*(j+1) - 3160 = 16423203268260658146231467800709252129+16423203268260658146231467800709255289*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=2541865828329) base (by decide) (by decide) j

theorem chain23 (E : Reserve) (w : Nat) (hw : 0 < w) :
    Converges (3^23*w - 3160) → Converges (3^16*w - 1) := by
  obtain ⟨p1,p2,p3,p4,p6⟩ := ordinarySources w hw
  intro h3160
  have h3164 := edge (leg1X w hw) (leg1Y w hw) (pay E _ p1) h3160
  have h1054 := edge (leg2X w hw) (leg2Y w hw) (pay E _ p2) h3164
  have h352 := edge (leg3X w hw) (leg3Y w hw) (pay E _ p3) h1054
  have h13 := edge (leg4X w hw) (leg4Y w hw) (pay E _ p4) h352
  have h10 := edge (leg5X w hw) (leg5Y w hw) (fifth E w hw) h13
  exact edge (leg6X w hw) (leg6Y w hw) (pay E _ p6) h10

theorem chain (E : Reserve) (N k : Nat) (hN : 23 ≤ N) (hk : 0 < k) :
    Converges (3^N*k - 3160) → Converges (3^(N-7)*k - 1) := by
  have e := chain23 E (3^(N-23)*k) (Nat.mul_pos (Nat.pow_pos (by decide)) hk)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show 23+(N-23)=N by omega,
      ← Nat.mul_assoc, ← Nat.pow_add, show 16+(N-23)=N-7 by omega] at e
  exact e

/-- 41 exponent steps, with 112 physical steps on each cut. -/
theorem bridge112 (E : Reserve) (k : Nat) (hk : 0 < k) :
    Converges (3^26 * (2^112*k - 1) - 1) → Converges (2^112*k - 1) := by
  intro h
  have h78 := (pathConv (cut112 k hk)).mp h
  have h71 : Converges (3^71*k-1) := chain E 78 k (by decide) hk h78
  have h112 : Converges (3^112*k-1) :=
    A1563R38.iterate (safe_sources E) 71 k 41 (by decide) hk h71
  exact (pathConv (oddPrefix 112 k hk)).mpr h112

theorem transferFamily (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h112 : 2^112 ∣ d+1) : Transfer (a t) := by
  have hd : 0 < d := by
    apply Nat.lt_of_not_ge
    intro hn
    have zd : d=0 := by omega
    rw [zd, Nat.mul_zero] at hb
    have := (prices t).1
    omega
  obtain ⟨px,py,pc⟩ := history t h d hd hb
  intro hx
  have hxd := (converges_shift _ (28+h)).mpr hx
  rw [px.1] at hxd
  have h26 := normalize E (13+h) d (by omega) hd hxd
  obtain ⟨k,eq⟩ := h112
  have hk : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h0
    rw [show k=0 by omega, Nat.mul_zero] at eq
    omega
  have cd : Converges d := by
    have route := bridge112 E k hk
    rw [← eq, Nat.add_sub_cancel] at route
    exact route h26
  have hc := converges_shift (X (c t)) (13+h)
  rw [pc.1] at hc
  have cy := A1563P28Chain119.pay E _ (phaseC t) (hc.mp cd)
  have hy := converges_shift (Y (a t)) 15
  rw [py.1] at hy
  exact hy.mp cy

theorem subsumes (d : Nat) (h114 : 2^114 ∣ d+1) : 2^112 ∣ d+1 := by
  obtain ⟨k,e⟩ := h114
  exact ⟨4*k, by rw [e, ← Nat.mul_assoc]⟩

theorem covers114 (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h114 : 2^114 ∣ d+1) : Transfer (a t) :=
  transferFamily E t h d hh hb (subsumes d h114)

def testT : Nat := 831090383681420951226735904445116563
def testD : Nat := 2^112*43757-1

theorem testGuard : B testT = 2^3 * testD ∧ testD%2=1 ∧
    2^112 ∣ testD+1 ∧ ¬2^113 ∣ testD+1 := by
  unfold testT testD B
  simp only [Nat.reducePow]
  refine ⟨by decide +kernel, by decide +kernel, ⟨43757,by decide +kernel⟩,?_⟩
  rintro ⟨z,hz⟩
  omega

/-- An explicit original in the exact valuation-112 branch. -/
theorem exact112 (E : Reserve) :
    Transfer 223094126120737191770502611901297291818219035 := by
  have eq : a testT = 223094126120737191770502611901297291818219035 := by
    unfold a testT
    omega
  rw [← eq]
  exact transferFamily E testT 3 testD (by decide) testGuard.1 testGuard.2.2.1

private theorem noPrefix1563 {i v : Nat} {rev : Bool}
    (phase : i%2048=1563) (pre : Base0Direct27.Prefix i v rev) : False := by
  cases pre <;> omega

private theorem bank_phase {i j : Nat} (hi : i%8192=5659)
    (row : A11Favorable.Bank i j) : (j+1)%4=1 := by
  cases row <;> unfold A11Favorable.a at hi <;> omega

theorem pendingJ49 : Live (a testT) ∧ ¬(Old (a testT) ∨ Family (a testT)) := by
  have phase : a testT%2048=1563 := by decide
  have hi : a testT%8192=5659 := by decide
  have eligible : Eligible0 (a testT) := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨b,e⟩; unfold a testT at e; omega
    · rintro ⟨b,e⟩; unfold a testT at e; omega
    · rintro (⟨c,k,d,e,_,_⟩ | ⟨c,k,d,e,_,_⟩) <;>
        (unfold a testT at e; omega)
  have direct : ¬Base0Direct27.Direct (a testT) := by
    rintro ⟨v,rev,h,c,pre,entry,odd,good⟩
    exact noPrefix1563 phase pre
  have no58 : ¬Base0Corte58Q12.Removed58 (a testT) := by
    intro hit
    have hp := Base0Corte58Q12.removed58Phase hit
    unfold a testT at hp
    omega
  have prior := A7971387.priorNo54 (a testT) (by decide)
    eligible (by decide) direct (by decide) (by decide) (by decide) no58
  have notFav : ¬CollatzResidualBase0Rank0A11Favorable.Removed (a testT) := by
    rintro ⟨_,_,j,h,u,row,entry,odd,good⟩
    have residue := bank_phase hi row
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at entry good; omega
    | succ h =>
        rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at entry
        omega
  have n38 : ¬A1563R38.Hit (a testT) := by
    rintro ⟨u,eq,_⟩
    unfold A1563History.seed a testT at eq
    omega
  have nj : ¬JointHit (a testT) := by
    rintro (h|h)
    · have hp := CollatzResidualBase0Rank0A111431.support h
      omega
    · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
        A11OrderedRestoration.Row1387 at h
      omega
  have live : Live (a testT) :=
    ⟨⟨prior,notFav,by omega,by omega,by omega,n38⟩,nj,
      by unfold Phase797; omega⟩
  have n36 : ¬A1563Cut36.Family (a testT) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut36.a a testT at eq
    omega
  have n47 : ¬A1563Cut47.Row (a testT) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut47.a a testT at eq
    omega
  have n4 : ¬A1563H4.Family (a testT) :=
    fun h => n36 (A1563Cut36.includesFamily h)
  have nh : ¬Hit (a testT) := fun h => n4 (A1563H4.includesHit h)
  have n34 : ¬A1563Cut34.Family (a testT) := by
    rintro ⟨u,eq⟩
    unfold A1563Cut34.a a testT at eq
    omega
  have n33 : ¬A1563P53J33Adapter.Family (a testT) := by
    rintro ⟨u,eq⟩
    unfold P53J33.a a testT at eq
    omega
  have n49 : ¬Family (a testT) := by
    rintro ⟨v,eq⟩
    unfold A1563J49.a a testT at eq
    omega
  refine ⟨live,?_⟩
  rintro (old49 | new49)
  case inr => exact n49 new49
  revert old49
  rintro ((old | (((hit | row) | h4) | h36)) | (p34 | j33))
  · rcases old with joint | p797
    · exact nj joint
    · exact live.2.2 p797
  · exact nh hit
  · exact n47 row
  · exact n4 h4
  · exact n36 h36
  · exact n34 p34
  · exact n33 j33

/-- No other factorisation at h≥3 could have put the witness in the older guard. -/
theorem outside114 (h d : Nat) (hh : 3 ≤ h) (hb : B testT = 2^h*d) :
    ¬2^114 ∣ d+1 := by
  by_cases eq : h = 3
  · rw [eq] at hb
    have same : d=testD := by have := testGuard.1; omega
    rw [same]
    unfold testD
    simp only [Nat.reducePow]
    rintro ⟨k,hk⟩
    omega
  · have hh4 : h = 4+(h-4) := by omega
    rw [hh4, Nat.pow_add, Nat.mul_assoc] at hb
    have e := testGuard.1
    have o := testGuard.2.1
    omega

theorem fresh (E : Reserve) :
    Live (a testT) ∧ ¬(Old (a testT) ∨ Family (a testT)) ∧
    (2^112 ∣ testD+1 ∧ ¬2^113 ∣ testD+1) ∧ Transfer (a testT) :=
  ⟨pendingJ49.1, pendingJ49.2, testGuard.2.2,
    transferFamily E testT 3 testD (by decide) testGuard.1 testGuard.2.2.1⟩

end A1563P28Chain112
