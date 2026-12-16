import CollatzResidualBase0Rank0A1563P28Q37

/-! A new six-source chain for P28 using only pointwise exterior transfers.
The full phase 1563 stays excluded from Reserve. The witness is tested against
the P28-112 and Q37 filters without using a theorem about the larger domain. -/
namespace A1563P28Chain110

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

open A1563P28Chain112 (Clean pay)

private theorem pathConv {x y l o b : Nat} {w : String}
    (p : Path x l y o b w) : Converges x ↔ Converges y := by
  have shift := converges_shift x l
  rw [p.1] at shift
  exact shift.symm

private theorem edge {i p q l j o r b e : Nat} {w z : String}
    (px : Path (X i) l p o b w) (py : Path (Y i) j q r e z)
    (tr : Transfer i) : Converges p → Converges q :=
  fun hp => (pathConv py).mp (tr ((pathConv px).mpr hp))

def u1 (w : Nat) := 15479341056*w - 2081
def u2 (w : Nat) := 52242776064*w - 7017
def u3 (w : Nat) := 278628139008*w - 37421
def u4 (w : Nat) := 3057647616*w - 413
def u5 (w : Nat) := 56623104*w - 9
def u6 (w : Nat) := 26873856*w - 5

theorem ordinarySources (w : Nat) (hw : 0 < w) :
    Clean (u1 w) ∧
    Clean (u2 w) ∧
    Clean (u3 w) ∧
    Clean (u4 w) ∧
    Clean (u5 w) ∧
    Clean (u6 w) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Clean u1
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u2
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u3
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u4
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u5
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  · unfold Clean u6
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem leg1X (w : Nat) (hw : 0 < w) :
    Path (X (u1 w)) 18 (3^21*w - 1405) 10 212489 "OOOOOEOOEEOEOEEEEO" := by
  have base : Path 46438016927 18 10460351798 10 212489 "OOOOOEOOEEOEOEEEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u1 (j+1)) = 46438016927+46438023168*j by unfold X u1; omega,
      show 3^21*(j+1) - 1405 = 10460351798+10460353203*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem leg1Y (w : Nat) (hw : 0 < w) :
    Path (Y (u1 w)) 18 (3^22*w - 4213) 9 1122389 "OEOOEEOEOEEEEEOOOO" := by
  have base : Path 417942152345 18 31381055396 9 1122389 "OEOOEEOEOEEEEEOOOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u1 (j+1)) = 417942152345+417942208512*j by unfold Y u1; omega,
      show 3^22*(j+1) - 4213 = 31381055396+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem leg2X (w : Nat) (hw : 0 < w) :
    Path (X (u2 w)) 15 (3^22*w - 4213) 8 50905 "OOOEOEOEOEEEEOO" := by
  have base : Path 156728307143 15 31381055396 8 50905 "OOOEOEOEOEEEEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u2 (j+1)) = 156728307143+156728328192*j by unfold X u2; omega,
      show 3^22*(j+1) - 4213 = 31381055396+31381059609*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=4782969) base (by decide) (by decide) j

theorem leg2Y (w : Nat) (hw : 0 < w) :
    Path (Y (u2 w)) 15 (3^23*w - 12643) 7 17269 "OEOEOEOEOEEOOEE" := by
  have base : Path 1410554764289 15 94143166184 7 17269 "OEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u2 (j+1)) = 1410554764289+1410554953728*j by unfold Y u2; omega,
      show 3^23*(j+1) - 12643 = 94143166184+94143178827*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=43046721) base (by decide) (by decide) j

theorem leg3X (w : Nat) (hw : 0 < w) :
    Path (X (u3 w)) 19 (3^23*w - 12643) 10 326605 "OOEOOEOEOEOEOEEOOEE" := by
  have base : Path 835884304763 19 94143166184 10 326605 "OOEOOEOEOEOEOEEOOEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u3 (j+1)) = 835884304763+835884417024*j by unfold X u3; omega,
      show 3^23*(j+1) - 12643 = 94143166184+94143178827*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=1594323) base (by decide) (by decide) j

theorem leg3Y (w : Nat) (hw : 0 < w) :
    Path (Y (u3 w)) 19 (3^20*w - 466) 5 1196113 "OEEEEEEEEEEEEEOOOEO" := by
  have base : Path 7522958742869 19 3486783935 5 1196113 "OEEEEEEEEEEEEEOOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u3 (j+1)) = 7522958742869+7522959753216*j by unfold Y u3; omega,
      show 3^20*(j+1) - 466 = 3486783935+3486784401*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=14348907) base (by decide) (by decide) j

theorem leg4X (w : Nat) (hw : 0 < w) :
    Path (X (u4 w)) 22 (3^20*w - 466) 13 17631887 "OOEOEOEEOEOOEOOOEEOOEO" := by
  have base : Path 9172941611 22 3486783935 13 17631887 "OOEOEOEEOEOOEOOOEEOOEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u4 (j+1)) = 9172941611+9172942848*j by unfold X u4; omega,
      show 3^20*(j+1) - 466 = 3486783935+3486784401*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=2187) base (by decide) (by decide) j

theorem leg4Y (w : Nat) (hw : 0 < w) :
    Path (Y (u4 w)) 22 (3^17*w - 17) 8 1727323 "OEEEOEOOEEEEEEOEOOOEEE" := by
  have base : Path 82556474501 22 129140146 8 1727323 "OEEEOEOOEEEEEEOEOOOEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u4 (j+1)) = 82556474501+82556485632*j by unfold Y u4; omega,
      show 3^17*(j+1) - 17 = 129140146+129140163*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) j

theorem leg5X (w : Nat) (hw : 0 < w) :
    Path (X (u5 w)) 21 (3^17*w - 17) 13 4206491 "OOOEOOOEEEOOOOEOOOEEE" := by
  have base : Path 169869287 21 129140146 13 4206491 "OOOEOOOEEEOOOOEOOOEEE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u5 (j+1)) = 169869287+169869312*j by unfold X u5; omega,
      show 3^17*(j+1) - 17 = 129140146+129140163*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=81) base (by decide) (by decide) j

theorem leg5Y (w : Nat) (hw : 0 < w) :
    Path (Y (u5 w)) 21 (3^16*w - 5) 10 2682167 "OEOEOOEEEOEEOOEEOEOOE" := by
  have base : Path 1528823585 21 43046716 10 2682167 "OEOEOOEEEOEEOOEEOEOOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u5 (j+1)) = 1528823585+1528823808*j by unfold Y u5; omega,
      show 3^16*(j+1) - 5 = 43046716+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=729) base (by decide) (by decide) j

theorem leg6X (w : Nat) (hw : 0 < w) :
    Path (X (u6 w)) 12 (3^16*w - 5) 7 7951 "OOEEOEOOEOOE" := by
  have base : Path 80621555 12 43046716 7 7951 "OOEEOEOOEOOE" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show X (u6 (j+1)) = 80621555+80621568*j by unfold X u6; omega,
      show 3^16*(j+1) - 5 = 43046716+43046721*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=19683) base (by decide) (by decide) j

theorem leg6Y (w : Nat) (hw : 0 < w) :
    Path (Y (u6 w)) 12 (3^15*w - 1) 4 5219 "OEEOEEEEEEOO" := by
  have base : Path 725593997 12 14348906 4 5219 "OEEOEEEEEEOO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show Y (u6 (j+1)) = 725593997+725594112*j by unfold Y u6; omega,
      show 3^15*(j+1) - 1 = 14348906+14348907*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=177147) base (by decide) (by decide) j

theorem cut110 (w : Nat) (hw : 0 < w) :
    Path (3^26 * (2^110*w - 1) - 1) 110 (3^76*w - 1405) 50 1006091580432820825406994806795450 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEO" := by
  have base : Path 3299530488812423540822476191227630759532396566 110 1824800363140073127359051977856582516 50 1006091580432820825406994806795450 "EOOEOEEOEEEOEOEEEOEOEEEEOEEOEEEOOEEOEOEEEEOOEEOOOEOEEOEOEEOOOEEOEOEOOOOEOOOOEEOEOOEEEOOEOEEEEOOOOEOOEEOEOEEEEO" := by
    unfold Path
    decide +kernel
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [show 3^26 * (2^110*(j+1) - 1) - 1 = 3299530488812423540822476191227630759532396566+3299530488812423540822476191227633301398224896*j by simp only [Nat.reducePow]; omega,
      show 3^76*(j+1) - 1405 = 1824800363140073127359051977856582516+1824800363140073127359051977856583921*j by simp only [Nat.reducePow]; omega]
  exact liftAffine (z:=2541865828329) base (by decide) (by decide) j

theorem chain21 (E : Reserve) (w : Nat) (hw : 0 < w) :
    Converges (3^21*w - 1405) → Converges (3^15*w - 1) := by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := ordinarySources w hw
  intro hx0
  have hx1 := edge (leg1X w hw) (leg1Y w hw) (pay E _ p1) hx0
  have hx2 := edge (leg2X w hw) (leg2Y w hw) (pay E _ p2) hx1
  have hx3 := edge (leg3X w hw) (leg3Y w hw) (pay E _ p3) hx2
  have hx4 := edge (leg4X w hw) (leg4Y w hw) (pay E _ p4) hx3
  have hx5 := edge (leg5X w hw) (leg5Y w hw) (pay E _ p5) hx4
  exact edge (leg6X w hw) (leg6Y w hw) (pay E _ p6) hx5

theorem chain (E : Reserve) (N k : Nat) (hN : 21 ≤ N) (hk : 0 < k) :
    Converges (3^N*k - 1405) → Converges (3^(N-6)*k - 1) := by
  have e := chain21 E (3^(N-21)*k) (Nat.mul_pos (Nat.pow_pos (by decide)) hk)
  rw [← Nat.mul_assoc, ← Nat.pow_add, show 21+(N-21)=N by omega,
      ← Nat.mul_assoc, ← Nat.pow_add, show 15+(N-21)=N-6 by omega] at e
  exact e

/-- 40 exponent steps, with 110 physical steps on each cut. -/
theorem bridge110 (E : Reserve) (k : Nat) (hk : 0 < k) :
    Converges (3^26 * (2^110*k - 1) - 1) → Converges (2^110*k - 1) := by
  intro h
  have h76 := (pathConv (cut110 k hk)).mp h
  have h70 : Converges (3^70*k-1) := chain E 76 k (by decide) hk h76
  have h110 : Converges (3^110*k-1) :=
    A1563R38.iterate (safe_sources E) 70 k 40 (by decide) hk h70
  exact (pathConv (oddPrefix 110 k hk)).mpr h110

theorem transferFamily (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h110 : 2^110 ∣ d+1) : Transfer (a t) := by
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
  obtain ⟨k,eq⟩ := h110
  have hk : 0 < k := by
    apply Nat.lt_of_not_ge
    intro h0
    rw [show k=0 by omega, Nat.mul_zero] at eq
    omega
  have cd : Converges d := by
    have route := bridge110 E k hk
    rw [← eq, Nat.add_sub_cancel] at route
    exact route h26
  have hc := converges_shift (X (c t)) (13+h)
  rw [pc.1] at hc
  have cy := A1563P28Chain119.pay E _ (phaseC t) (hc.mp cd)
  have hy := converges_shift (Y (a t)) 15
  rw [py.1] at hy
  exact hy.mp cy

theorem subsumes (d : Nat) (h112 : 2^112 ∣ d+1) : 2^110 ∣ d+1 := by
  obtain ⟨k,e⟩ := h112
  exact ⟨4*k, by rw [e, ← Nat.mul_assoc]⟩

theorem covers112 (E : Reserve) (t h d : Nat) (hh : 3 ≤ h)
    (hb : B t = 2^h*d) (h112 : 2^112 ∣ d+1) : Transfer (a t) :=
  transferFamily E t h d hh hb (subsumes d h112)

def testT : Nat := 550706353320540259286089102667231379
def testD : Nat := 2^110*115979-1

theorem testGuard : B testT = 2^3 * testD ∧ testD%2=1 ∧
    2^110 ∣ testD+1 ∧ ¬2^111 ∣ testD+1 := by
  unfold testT testD B
  simp only [Nat.reducePow]
  refine ⟨by decide +kernel, by decide +kernel, ⟨115979,by decide +kernel⟩,?_⟩
  rintro ⟨z,hz⟩
  omega

/-- An explicit original in the exact valuation-110 branch. -/
theorem exact110 (E : Reserve) :
    Transfer 147829111075696338667819562731109071735535131 := by
  have eq : a testT = 147829111075696338667819562731109071735535131 := by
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
theorem outside112 (h d : Nat) (hh : 3 ≤ h) (hb : B testT = 2^h*d) :
    ¬2^112 ∣ d+1 := by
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

theorem outsideAdded : ¬CollatzResidualBase0Rank0A1563P28Q37.Added (a testT) := by
  rintro (⟨t,h,d,e,hh,hb,hd⟩ | ⟨v,ev⟩)
  · have eq : t = testT := by unfold a at e; omega
    subst t
    exact outside112 h d hh hb hd
  · unfold A1563Q37.a a testT at ev
    omega

theorem fresh (E : Reserve) :
    Live (a testT) ∧ ¬(CollatzResidualBase0Rank0A1563P28Q37.Old (a testT) ∨
    CollatzResidualBase0Rank0A1563P28Q37.Added (a testT)) ∧
    (2^110 ∣ testD+1 ∧ ¬2^111 ∣ testD+1) ∧ Transfer (a testT) :=
  ⟨pendingJ49.1, fun h => h.elim pendingJ49.2 outsideAdded, testGuard.2.2,
    transferFamily E testT 3 testD (by decide) testGuard.1 testGuard.2.2.1⟩

end A1563P28Chain110
