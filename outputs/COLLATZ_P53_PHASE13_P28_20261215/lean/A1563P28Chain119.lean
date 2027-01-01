import A1563Clock

/-! Local P28 chain under Reserve. All four links are oriented from X to Y.
The assumption omits *every* index in row 1563. No equivalence to global
convergence is used to discharge a source. -/
namespace A1563P28Chain119

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open A1563Clock (Reserve safe_sources)
open Base0Direct27 (Book oddCost oddPrefix)
open A1563History (compose fromPath)

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def a (t : Nat) := 256161307 + 268435456*t
def c (t : Nat) := 1899633 + 1990656*t
def B (t : Nat) := 2087 + 2187*t

theorem support (t : Nat) : a t % 2048 = 1563 := by unfold a; omega
theorem prices (t : Nat) : 0 < B t ∧ B t < c t ∧ c t < a t := by
  unfold B c a
  omega

/-- The first four pairs are the chain at N=20. Rescale w by 3^(N-20)
for arbitrary N≥20. Each u is the actual source index on positive inputs. -/
def u1 (w : Nat) := 4897760256*w - 105
def u2 (w : Nat) := 26121388032*w - 557
def u3 (w : Nat) := 1289945088*w - 29
def u4 (w : Nat) := 181398528*w - 5

/-- Checked separately from the dynamics. -/
def Phase (i : Nat) : Prop :=
  (i%1024 = 919 ∧ i%54 = 3) ∨ (i%1024 = 467 ∧ i%54 = 37) ∨
  (i%1024 = 995 ∧ i%54 = 25) ∨ (i%1024 = 1019 ∧ i%54 = 49) ∨
  (i%8192 = 7281 ∧ i%54 = 21)

theorem phaseU (w : Nat) (hw : 0 < w) :
    Phase (u1 w) ∧ Phase (u2 w) ∧ Phase (u3 w) ∧ Phase (u4 w) := by
  unfold Phase u1 u2 u3 u4
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr (Or.inl ?_)),
    Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩ <;> omega

theorem phaseC (t : Nat) : Phase (c t) := by
  unfold Phase c
  right; right; right; right
  omega

theorem exterior (i : Nat) (h : Phase i) : i%2048 ≠ 1563 := by
  unfold Phase at h
  omega

theorem eligible (i : Nat) (h : Phase i) : Eligible0 i := by
  unfold Phase at h
  refine ⟨?_,?_,?_⟩
  · rintro ⟨s,e⟩; omega
  · rintro ⟨s,e⟩; omega
  · rintro (⟨j,l,d,e,_,_⟩ | ⟨j,l,d,e,g,_⟩)
    · omega
    · rw [Nat.mul_assoc 32] at g
      omega

theorem pay (E : Reserve) (i : Nat) (h : Phase i) : Transfer i := by
  have row := exterior i h
  have el := eligible i h
  unfold Phase at h
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  have no58 : ¬ Base0Corte58Q12.Removed58 i := by
    rintro ⟨j,_,hj⟩
    have key : i%8192=3633 := by
      rw [hj]
      unfold Base0Corte58Q12.a58
      omega
    omega
  have prior := A7971387.priorNo54 i (by omega) el (by omega) direct
    (by omega) (by omega) (by omega) no58
  apply E i prior fav (by omega) (by omega) (by omega)
  · exact fun hit => row (A1563R38.support hit)
  · rintro ((hit | h797) | h1563)
    · rcases hit with h1431 | rows
      · have := CollatzResidualBase0Rank0A111431.support h1431
        omega
      · unfold A11OrderedRestoration.Rows A11OrderedRestoration.Row1917
          A11OrderedRestoration.Row1387 at rows
        omega
    · unfold A797Prelude.Phase797 at h797
      omega
    · exact row h1563

theorem leg1X (w : Nat) (hw : 0 < w) :
    Path (X (u1 w)) 10 (3^20*w - 74) 5 283 "OOOEOEOEEE" := by
  have base : Path 14693280455 10 3486784327 5 283 "OOOEOEOEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u1 (j+1)) = 14693280455+14693280768*j by unfold X u1; omega,
      show 3^20*(j+1) - 74 = 3486784327+3486784401*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=14348907) base (by decide) (by decide) j

theorem leg1Y (w : Nat) (hw : 0 < w) :
    Path (Y (u1 w)) 10 (3^22*w - 667) 5 1037 "OEOEOEOEEO" := by
  have base : Path 132239524097 10 31381058942 5 1037 "OEOEOEOEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u1 (j+1)) = 132239524097+132239526912*j by unfold Y u1; omega,
      show 3^22*(j+1) - 667 = 31381058942+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=129140163) base (by decide) (by decide) j

theorem leg2X (w : Nat) (hw : 0 < w) :
    Path (X (u2 w)) 14 (3^22*w - 667) 8 22181 "OOEOOEOEOEOEEO" := by
  have base : Path 78364162427 14 31381058942 8 22181 "OOEOOEOEOEOEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u2 (j+1)) = 78364162427+78364164096*j by unfold X u2; omega,
      show 3^22*(j+1) - 667 = 31381058942+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem leg2Y (w : Nat) (hw : 0 < w) :
    Path (Y (u2 w)) 14 (3^18*w - 8) 2 4099 "OEEEEEEEEEEEOE" := by
  have base : Path 705277461845 14 387420481 2 4099 "OEEEEEEEEEEEOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u2 (j+1)) = 705277461845+705277476864*j by unfold Y u2; omega,
      show 3^18*(j+1) - 8 = 387420481+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=43046721) base (by decide) (by decide) j

theorem leg3X (w : Nat) (hw : 0 < w) :
    Path (X (u3 w)) 16 (3^18*w - 8) 8 33397 "OOEOEOEOOEOEEEOE" := by
  have base : Path 3869835179 16 387420481 8 33397 "OOEOEOEOOEOEEEOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u3 (j+1)) = 3869835179+3869835264*j by unfold X u3; omega,
      show 3^18*(j+1) - 8 = 387420481+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=59049) base (by decide) (by decide) j

theorem leg3Y (w : Nat) (hw : 0 < w) :
    Path (Y (u3 w)) 16 (3^18*w - 7) 6 97475 "OEEEOEOEEEEEOOEO" := by
  have base : Path 34828516613 16 387420482 6 97475 "OEEEOEOEEEEEOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u3 (j+1)) = 34828516613+34828517376*j by unfold Y u3; omega,
      show 3^18*(j+1) - 7 = 387420482+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) j

theorem leg4X (w : Nat) (hw : 0 < w) :
    Path (X (u4 w)) 10 (3^18*w - 7) 6 2309 "OOEEOEOOEO" := by
  have base : Path 544195571 10 387420482 6 2309 "OOEEOEOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u4 (j+1)) = 544195571+544195584*j by unfold X u4; omega,
      show 3^18*(j+1) - 7 = 387420482+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=531441) base (by decide) (by decide) j

theorem leg4Y (w : Nat) (hw : 0 < w) :
    Path (Y (u4 w)) 10 (3^16*w - 1) 2 11 "OEEOEEEEEE" := by
  have base : Path 4897760141 10 43046720 2 11 "OEEOEEEEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u4 (j+1)) = 4897760141+4897760256*j by unfold Y u4; omega,
      show 3^16*(j+1) - 1 = 43046720+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem originalX (t : Nat) :
    Path (X (a t)) 28 (3^13 * B t - 1) 19 26524162559 "OOEEOOOOEEOEOEEEEOOOOOOOOOOO" := by
  have base : Path 768483923 28 3327352100 19 26524162559 "OOEEOOOOEEOEOEEEEOOOOOOOOOOO" := by
    unfold Path
    decide +kernel
  rw [show X (a t) = 768483923+805306368*t by unfold X a; omega,
      show 3^13 * B t - 1 = 3327352100+3486784401*t by unfold B; simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=3) base (by decide) (by decide) t

theorem originalY (t : Nat) :
    Path (Y (a t)) 15 (Y (c t)) 5 17161 "OEEOEOOEEEEEEEO" := by
  have base : Path 6916355309 15 51290111 5 17161 "OEEOEOOEEEEEEEO" := by
    unfold Path
    decide +kernel
  rw [show Y (a t) = 6916355309+7247757312*t by unfold Y a; omega,
      show Y (c t) = 51290111+53747712*t by unfold Y c; omega]
  exact liftAffine (z:=221184) base (by decide) (by decide) t

theorem sourceX (t : Nat) :
    Path (X (c t)) 13 (B t) 1 1 "OEEEEEEEEEEEE" := by
  have base : Path 5698901 13 2087 1 1 "OEEEEEEEEEEEE" := by
    unfold Path
    decide +kernel
  rw [show X (c t) = 5698901+5971968*t by unfold X c; omega,
      show B t = 2087+2187*t by unfold B; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) t

theorem cut119 (w : Nat) (hw : 0 < w) :
    Path (3^26 * (2^119*w - 1) - 1) 119 (3^79*w - 74) 53 88173960759470386921222191651813278 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOOEEEOEEE" := by
  have base : Path 1689359610271960852901107809908548247774025318422 119 49269609804781974438694403402127765793 53 88173960759470386921222191651813278 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOOEEEOEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show 3^26 * (2^119*(j+1) - 1) - 1 = 1689359610271960852901107809908548247774025318422+1689359610271960852901107809908548250315891146752*j by simp only [Nat.reducePow]; omega,
      show 3^79*(j+1) - 74 = 49269609804781974438694403402127765793+49269609804781974438694403402127765867*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=2541865828329) base (by decide) (by decide) j


private theorem pathConv {x y l o b : Nat} {w : String}
    (p : Path x l y o b w) : Converges x ↔ Converges y := by
  have shift := converges_shift x l
  rw [p.1] at shift
  exact shift.symm

private theorem edge {i p q l j o r b e : Nat} {w z : String}
    (px : Path (X i) l p o b w) (py : Path (Y i) j q r e z)
    (tr : Transfer i) : Converges p → Converges q :=
  fun hp => (pathConv py).mp (tr ((pathConv px).mpr hp))

/-- The order matters: a transfer is only applied from X to Y. -/
theorem chain20 (E : Reserve) (w : Nat) (hw : 0 < w) :
    Converges (3^20*w - 74) → Converges (3^16*w - 1) := by
  obtain ⟨p1,p2,p3,p4⟩ := phaseU w hw
  intro h74
  have h667 := edge (leg1X w hw) (leg1Y w hw) (pay E _ p1) h74
  have h8 := edge (leg2X w hw) (leg2Y w hw) (pay E _ p2) h667
  have h7 := edge (leg3X w hw) (leg3Y w hw) (pay E _ p3) h8
  exact edge (leg4X w hw) (leg4Y w hw) (pay E _ p4) h7

/-- Uniform exponent shift, using only the pointwise sources above. -/
theorem chain (E : Reserve) (N k : Nat) (hN : 20 ≤ N) (hk : 0 < k) :
    Converges (3^N*k - 74) → Converges (3^(N-4)*k - 1) := by
  have e := chain20 E (3^(N-20)*k) (Nat.mul_pos (Nat.pow_pos (by decide)) hk)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show 20+(N-20)=N by omega,
      ← Nat.mul_assoc, ← Nat.pow_add, show 16+(N-20)=N-4 by omega] at e
  exact e

/-- The 44 logical steps are separate from the two 119-step physical paths. -/
theorem bridge119 (E : Reserve) (k : Nat) (hk : 0 < k) :
    Converges (3^26 * (2^119*k - 1) - 1) → Converges (2^119*k - 1) := by
  intro h
  have h79 := (pathConv (cut119 k hk)).mp h
  have h75 : Converges (3^75*k-1) := chain E 79 k (by decide) hk h79
  have h119 : Converges (3^119*k-1) :=
    A1563R38.iterate (safe_sources E) 75 k 44 (by decide) hk h75
  exact (pathConv (oddPrefix 119 k hk)).mpr h119

/-- The down-step is 7 up followed by 8 down, never the converse of a transfer. -/
theorem downOne (E : Reserve) (n d : Nat) (hn : 26 ≤ n) (hd : 0 < d) :
    Converges (3^(n+1)*d-1) → Converges (3^n*d-1) := by
  have down := A1563Bridge.step8 (safe_sources E)
    (t:=3^(n-26)*d) (Nat.mul_pos (Nat.pow_pos (by decide)) hd)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show 34+(n-26)=n+1+7 by omega,
      ← Nat.mul_assoc, ← Nat.pow_add, show 26+(n-26)=n by omega] at down
  exact fun h => down (A1563R38.iterate (safe_sources E) (n+1) d 7 (by omega) hd h)

theorem normalize (E : Reserve) (n d : Nat) (hn : 16 ≤ n) (hd : 0 < d) :
    Converges (3^n*d-1) → Converges (3^26*d-1) := by
  by_cases low : n ≤ 26
  · have lift := A1563R38.iterate (safe_sources E) n d (26-n) hn hd
    rw [show n+(26-n)=26 by omega] at lift
    exact lift
  · have drop : ∀ m : Nat, Converges (3^(26+m)*d-1) → Converges (3^26*d-1) := by
      intro m
      induction m with
      | zero => exact fun h => h
      | succ m ih => exact fun h => ih (downOne E (26+m) d (by omega) hd h)
    have out := drop (n-26)
    rw [show 26+(n-26)=n by omega] at out
    exact out

theorem halves (h d : Nat) : Book (2^h*d) h d 0 0 := by
  induction h with
  | zero => simp [Book, orbit, oddCount, additive]
  | succ h ih =>
    have p := compose (A1563History.half (2^h*d)) ih
    rw [Nat.pow_succ, Nat.mul_comm (2^h) 2, Nat.mul_assoc]
    simpa only [Nat.add_comm 1 h, Nat.zero_add, Nat.mul_zero] using p

/-- Original X clock 28+h, original Y clock 15. The third book is for c alone. -/
theorem history (t h d : Nat) (hd : 0 < d) (hb : B t = 2^h*d) :
    Book (X (a t)) (28+h) (3^(13+h)*d-1) (19+h)
      (3^h*26524162559 + 2^28*oddCost h) ∧
    Book (Y (a t)) 15 (Y (c t)) 5 17161 ∧
    Book (X (c t)) (13+h) d 1 1 := by
  have x := fromPath (originalX t)
  have ex : 3^13 * B t = 2^h * (3^13*d) := by
    rw [hb, ← Nat.mul_assoc, Nat.mul_comm (3^13) (2^h), Nat.mul_assoc]
  rw [ex] at x
  have hp := compose x (fromPath (oddPrefix h (3^13*d) (Nat.mul_pos (by decide) hd)))
  rw [← Nat.mul_assoc (3^h) (3^13), ← Nat.pow_add, Nat.add_comm h 13] at hp
  have cx := fromPath (sourceX t)
  rw [hb] at cx
  exact ⟨hp, fromPath (originalY t), by
    simpa only [Nat.zero_add, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_zero]
      using compose cx (halves h d)⟩

/-- Covers the whole 2^119 divisibility guard, in particular exact valuation
119. No old Remaining0 or IH over smaller indices is a premise. -/
theorem transferFamily (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h119 : 2^119 ∣ d+1) : Transfer (a t) := by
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
  obtain ⟨k,eq⟩ := h119
  have hk : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h0
    rw [show k=0 by omega, Nat.mul_zero] at eq
    omega
  have cd : Converges d := by
    have route := bridge119 E k hk
    rw [← eq, Nat.add_sub_cancel] at route
    exact route h26
  have hc := converges_shift (X (c t)) (13+h)
  rw [pc.1] at hc
  have cy := pay E _ (phaseC t) (hc.mp cd)
  have hy := converges_shift (Y (a t)) 15
  rw [py.1] at hy
  exact hy.mp cy

def testT : Nat := 246447500979812907091233334261872537747
def testD : Nat := 2^119*101371-1

theorem testGuard : B testT = 2^3 * testD ∧ testD%2=1 ∧
    2^119 ∣ testD+1 ∧ ¬2^120 ∣ testD+1 := by
  unfold testT testD B
  simp only [Nat.reducePow]
  refine ⟨by decide +kernel, by decide +kernel, ⟨101371,by decide +kernel⟩,?_⟩
  rintro ⟨z,hz⟩
  omega

/-- An explicit original in the exact valuation-119 branch. -/
theorem exact119 (E : Reserve) :
    Transfer 66155247305576524509720853684986178084249318939 := by
  have eq : a testT = 66155247305576524509720853684986178084249318939 := by
    unfold a testT
    omega
  rw [← eq]
  exact transferFamily E testT 3 testD (by decide) testGuard.1 testGuard.2.2.1

end A1563P28Chain119
