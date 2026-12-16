import A1563P28Chain119
import CollatzResidualBase0Rank0A1563J49

/-! P28 for 2^114 ∣ d+1. The proof uses the original histories, three
forward transfers and a final link through c. Reserve omits all of row 1563.
J49 is used solely to check that the witness was still pending. -/
namespace A1563P28Chain114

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

/-- At exponent N use w = 3^(N-22)*k. -/
def u1 (w : Nat) := 17414258688*w - 441
def u2 (w : Nat) := 1088391168*w - 29
def u3 (w : Nat) := 120932352*w - 5

def Phase (i : Nat) : Prop :=
  (i%2048 = 1607 ∧ i%54 = 45) ∨ (i%2048 = 2019 ∧ i%54 = 25) ∨
  (i%2048 = 2043 ∧ i%54 = 49)

theorem phaseU (w : Nat) (hw : 0 < w) :
    Phase (u1 w) ∧ Phase (u2 w) ∧ Phase (u3 w) := by
  unfold Phase u1 u2 u3
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_)⟩ <;> omega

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
    intro hit
    have := Base0Corte58Q12.removed58Phase hit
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

theorem outsideSources (w t : Nat) (hw : 0 < w) :
    u1 w % 2048 ≠ 1563 ∧ u2 w % 2048 ≠ 1563 ∧
    u3 w % 2048 ≠ 1563 ∧ c t % 2048 ≠ 1563 := by
  obtain ⟨p1,p2,p3⟩ := phaseU w hw
  exact ⟨exterior _ p1, exterior _ p2, exterior _ p3, A1563P28Chain119.exterior _ (phaseC t)⟩

theorem leg1X (w : Nat) (hw : 0 < w) :
    Path (X (u1 w)) 15 (3^22*w - 790) 9 114523 "OOOEEEOOEEOOOEO" := by
  have base : Path 52242774743 15 31381058819 9 114523 "OOOEEEOOEEOOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u1 (j+1)) = 52242774743+52242776064*j by unfold X u1; omega,
      show 3^22*(j+1) - 790 = 31381058819+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem leg1Y (w : Nat) (hw : 0 < w) :
    Path (Y (u1 w)) 15 (3^20*w - 88) 5 4957 "OEOEEOEOEEEEOEE" := by
  have base : Path 470184972689 15 3486784313 5 4957 "OEOEEOEOEEEEOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u1 (j+1)) = 470184972689+470184984576*j by unfold Y u1; omega,
      show 3^20*(j+1) - 88 = 3486784313+3486784401*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=14348907) base (by decide) (by decide) j

theorem leg2X (w : Nat) (hw : 0 < w) :
    Path (X (u2 w)) 11 (3^20*w - 88) 7 5671 "OOEOEOEOOEO" := by
  have base : Path 3265173419 11 3486784313 7 5671 "OOEOEOEOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u2 (j+1)) = 3265173419+3265173504*j by unfold X u2; omega,
      show 3^20*(j+1) - 88 = 3486784313+3486784401*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem leg2Y (w : Nat) (hw : 0 < w) :
    Path (Y (u2 w)) 11 (3^18*w - 10) 3 121 "OEEEOEOEEEE" := by
  have base : Path 29386560773 11 387420479 3 121 "OEEEOEOEEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u2 (j+1)) = 29386560773+29386561536*j by unfold Y u2; omega,
      show 3^18*(j+1) - 10 = 387420479+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=14348907) base (by decide) (by decide) j

theorem leg3X (w : Nat) (hw : 0 < w) :
    Path (X (u3 w)) 11 (3^18*w - 10) 7 7951 "OOEEOEOOEOO" := by
  have base : Path 362797043 11 387420479 7 7951 "OOEEOEOOEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u3 (j+1)) = 362797043+362797056*j by unfold X u3; omega,
      show 3^18*(j+1) - 10 = 387420479+387420489*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem leg3Y (w : Nat) (hw : 0 < w) :
    Path (Y (u3 w)) 11 (3^16*w - 1) 3 1057 "OEEOEEEEEEO" := by
  have base : Path 3265173389 11 43046720 3 1057 "OEEOEEEEEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u3 (j+1)) = 3265173389+3265173504*j by unfold Y u3; omega,
      show 3^16*(j+1) - 1 = 43046720+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem cut114 (w : Nat) (hw : 0 < w) :
    Path (3^26 * (2^114*w - 1) - 1) 114 (3^78*w - 790) 52 15545195297063921964326073672684170 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOOEE" := by
  have base : Path 52792487820998776653159619059642130280505770006 114 16423203268260658146231467800709254499 52 15545195297063921964326073672684170 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEOOOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show 3^26 * (2^114*(j+1) - 1) - 1 = 52792487820998776653159619059642130280505770006+52792487820998776653159619059642132822371598336*j by simp only [Nat.reducePow]; omega,
      show 3^78*(j+1) - 790 = 16423203268260658146231467800709254499+16423203268260658146231467800709255289*j by simp only [Nat.reducePow]; omega]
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

theorem chain22 (E : Reserve) (w : Nat) (hw : 0 < w) :
    Converges (3^22*w - 790) → Converges (3^16*w - 1) := by
  obtain ⟨p1,p2,p3⟩ := phaseU w hw
  intro h790
  have h88 := edge (leg1X w hw) (leg1Y w hw) (pay E _ p1) h790
  have h10 := edge (leg2X w hw) (leg2Y w hw) (pay E _ p2) h88
  exact edge (leg3X w hw) (leg3Y w hw) (pay E _ p3) h10

theorem chain (E : Reserve) (N k : Nat) (hN : 22 ≤ N) (hk : 0 < k) :
    Converges (3^N*k - 790) → Converges (3^(N-6)*k - 1) := by
  have e := chain22 E (3^(N-22)*k) (Nat.mul_pos (Nat.pow_pos (by decide)) hk)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show 22+(N-22)=N by omega,
      ← Nat.mul_assoc, ← Nat.pow_add, show 16+(N-22)=N-6 by omega] at e
  exact e

/-- The 42 exponent steps are logical. Each physical cut takes 114 steps. -/
theorem bridge114 (E : Reserve) (k : Nat) (hk : 0 < k) :
    Converges (3^26 * (2^114*k - 1) - 1) → Converges (2^114*k - 1) := by
  intro h
  have h78 := (pathConv (cut114 k hk)).mp h
  have h72 : Converges (3^72*k-1) := chain E 78 k (by decide) hk h78
  have h114 : Converges (3^114*k-1) :=
    A1563R38.iterate (safe_sources E) 72 k 42 (by decide) hk h72
  exact (pathConv (oddPrefix 114 k hk)).mpr h114

theorem transferFamily (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h114 : 2^114 ∣ d+1) : Transfer (a t) := by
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
  obtain ⟨k,eq⟩ := h114
  have hk : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h0
    rw [show k=0 by omega, Nat.mul_zero] at eq
    omega
  have cd : Converges d := by
    have route := bridge114 E k hk
    rw [← eq, Nat.add_sub_cancel] at route
    exact route h26
  have hc := converges_shift (X (c t)) (13+h)
  rw [pc.1] at hc
  have cy := A1563P28Chain119.pay E _ (phaseC t) (hc.mp cd)
  have hy := converges_shift (Y (a t)) 15
  rw [py.1] at hy
  exact hy.mp cy

theorem subsumes (d : Nat) (h119 : 2^119 ∣ d+1) : 2^114 ∣ d+1 := by
  obtain ⟨k,e⟩ := h119
  exact ⟨32*k, by rw [e, ← Nat.mul_assoc]⟩

theorem covers119 (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h119 : 2^119 ∣ d+1) : Transfer (a t) :=
  transferFamily E t h d hh hb (subsumes d h119)

def testT : Nat := 8681843233786080325564846354225901715
def testD : Nat := 2^114*114275-1

theorem testGuard : B testT = 2^3 * testD ∧ testD%2=1 ∧
    2^114 ∣ testD+1 ∧ ¬2^115 ∣ testD+1 := by
  unfold testT testD B
  simp only [Nat.reducePow]
  refine ⟨by decide +kernel, by decide +kernel, ⟨114275,by decide +kernel⟩,?_⟩
  rintro ⟨z,hz⟩
  omega

/-- An explicit original in the exact valuation-114 branch. -/
theorem exact114 (E : Reserve) :
    Transfer 2330514547381881078645627988666567454133368347 := by
  have eq : a testT = 2330514547381881078645627988666567454133368347 := by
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
theorem outside119 (h d : Nat) (hh : 3 ≤ h) (hb : B testT = 2^h*d) :
    ¬2^119 ∣ d+1 := by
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
    (2^114 ∣ testD+1 ∧ ¬2^115 ∣ testD+1) ∧ Transfer (a testT) :=
  ⟨pendingJ49.1, pendingJ49.2, testGuard.2.2,
    transferFamily E testT 3 testD (by decide) testGuard.1 testGuard.2.2.1⟩

end A1563P28Chain114
