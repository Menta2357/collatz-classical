import R23Label205

namespace R23Label205Closure
open TerrasClock CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
open R23Label205 (a b)
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def j (w : Nat) : Nat := 3726522453+18345885696*w
def z (w : Nat) : Nat := 12577013281+61917364224*w
def d (w : Nat) : Nat := 44718269451+220150628352*w

theorem jX (w : Nat) : Path (X (j w)) 23 (R23EvenRule.M w+1) 12 13355791
    "OEOEOEOEEOEEOOOEOOOEOEE" := by
  have book : Path 11179567361 23 708255824 12 13355791
      "OEOEOEOEEOEEOOOEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (j w)=11179567361+55037657088*w by unfold X j; omega,
      show R23EvenRule.M w+1=708255824+3486784401*w by unfold R23EvenRule.M; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) w

theorem jY (w : Nat) : Path (Y (j w)) 23 (R23EvenRule.M w) 10 4849085
    "OOEOEEOEOEEEOEEOOEOEEOE" := by
  have book : Path 100616106251 23 708255823 10 4849085
      "OOEOEEOEOEEEOEEOOEOEEOE" := by unfold Path; decide +kernel
  rw [show Y (j w)=100616106251+495338913792*w by unfold Y j; omega,
      show R23EvenRule.M w=708255823+3486784401*w by unfold R23EvenRule.M; omega]
  exact liftAffine (z:=59049) book (by decide) (by decide) w

theorem bX (w : Nat) : Path (X (b w)) 12 (R23EvenRule.M w) 6 2047
    "OEOOOOEEEEOE" := by
  have book : Path 3979445609 12 708255823 6 2047 "OEOOOOEEEEOE" := by
    unfold Path; decide +kernel
  rw [show X (b w)=3979445609+19591041024*w by unfold X b; omega,
      show R23EvenRule.M w=708255823+3486784401*w by unfold R23EvenRule.M; omega]
  exact liftAffine (z:=4782969) book (by decide) (by decide) w

theorem zX (w : Nat) : Path (X (z w)) 20 (R23EvenRule.M w) 9 588913
    "OEEEOOEEOEOOOOEEEEOE" := by
  have book : Path 37731039845 20 708255823 9 588913
      "OEEEOOEEOEOOOOEEEEOE" := by unfold Path; decide +kernel
  rw [show X (z w)=37731039845+185752092672*w by unfold X z; omega,
      show R23EvenRule.M w=708255823+3486784401*w by unfold R23EvenRule.M; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) w

theorem zY (w : Nat) : Path (Y (z w)) 20 (3*R23EvenRule.M w-1) 8 705041
    "OOOOEEEOEEEEEOEOEEEO" := by
  have book : Path 339579358607 20 2124767468 8 705041
      "OOOOEEEOEEEEEOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (z w)=339579358607+1671768834048*w by unfold Y z; omega,
      show 3*R23EvenRule.M w-1=2124767468+10460353203*w by
        unfold R23EvenRule.M; omega]
  exact liftAffine (z:=1594323) book (by decide) (by decide) w

theorem dX (w : Nat) : Path (X (d w)) 25 (R23EvenRule.M w+1) 11 49348783
    "OOEEEEOEEEEOEEOOOEOOOEOEE" := by
  have book : Path 134154808355 25 708255824 11 49348783
      "OOEEEEOEEEEOEEOOOEOOOEOEE" := by unfold Path; decide +kernel
  rw [show X (d w)=134154808355+660451885056*w by unfold X d; omega,
      show R23EvenRule.M w+1=708255824+3486784401*w by unfold R23EvenRule.M; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) w

theorem dY (w : Nat) : Path (Y (d w)) 25 (3*R23EvenRule.M w-1) 10 13710523
    "OEEOOOEEOEOEEEEEOOEEEOOEE" := by
  have book : Path 1207393275197 25 2124767468 10 13710523
      "OEEOOOEEOEOEEEEEOOEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (d w)=1207393275197+5944066965504*w by unfold Y d; omega,
      show 3*R23EvenRule.M w-1=2124767468+10460353203*w by
        unfold R23EvenRule.M; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) w

theorem transferBiffZ (w : Nat) : Transfer (b w) ↔ Transfer (z w) := by
  have hx := P53Three.meeting (bX w) (zX w)
  have zY' : Path (Y (z w)) 20 (2124767468+10460353203*w) 8 705041
      "OOOOEEEOEEEEEOEOEEEO" := by
    have h := zY w
    have heq : 3*R23EvenRule.M w-1=2124767468+10460353203*w := by
      unfold R23EvenRule.M
      omega
    rw [heq] at h
    exact h
  have hy := P53Three.meeting (R23Label205.sourceY w) zY'
  constructor
  · intro hb hz
    exact hy.mp (hb (hx.mpr hz))
  · intro hz hb
    exact hy.mpr (hz (hx.mp hb))

theorem transferAiffD (w : Nat) : Transfer (a w) ↔ Transfer (d w) := by
  have hx := P53Three.meeting (R23EvenRule.prefixX w) (dX w)
  have hy := P53Three.meeting (R23EvenRule.prefixY w) (dY w)
  constructor
  · intro ha hd
    exact hy.mp (ha (hx.mpr hd))
  · intro hd ha
    exact hy.mpr (hd (hx.mp ha))

private def Phase (i : Nat) : Prop :=
  i%2048=85 ∨ i%2048=1569 ∨ i%2048=1035

private theorem actual {i : Nat} (hp : Phase i) (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      cases pre <;> unfold Phase at hp <;> omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a Phase at hp <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,
    by unfold P53Local521.Target; unfold Phase at hp; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by unfold Phase at hp; omega)
      (by unfold Phase at hp; omega) (by unfold Phase at hp; omega) old
  · unfold Phase at hp; omega
  · unfold P53E199.Family at e199
    unfold Phase at hp
    omega
  · unfold Phase at hp; omega
  · unfold Phase at hp; omega
  · unfold Phase at hp; omega
  · exact (by unfold P53Local322.Target; unfold Phase at hp; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; unfold Phase at hp; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; unfold Phase at hp; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; unfold Phase at hp; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; unfold Phase at hp; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; unfold Phase at hp; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; unfold Phase at hp; omega : ¬P53Local49.Target i) ph49

theorem liveJ (w : Nat) : Live (j w) :=
  actual (by unfold Phase j; omega)
    (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveZ (w : Nat) : Live (z w) :=
  actual (by unfold Phase z; omega)
    (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel))
theorem liveD (w : Nat) : Live (d w) :=
  actual (by unfold Phase d; omega)
    (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel))

private theorem familyPhase {i : Nat} (hf : R23Label205.Family i) : i%2048=51 := by
  obtain ⟨w,rfl⟩ := hf
  unfold R23Label205.a R23EvenRule.a
  omega

private theorem retained {i : Nat} (rem : R23Label205.RemainingR23)
    (live : Live i) (hp : Phase i) : Transfer i := by
  apply rem i live
  · intro h
    have p := Dual51.addedPhase h
    unfold Phase at hp
    omega
  · intro h
    have p := Dual51.oldPhase h
    unfold Phase at hp
    omega
  · rintro (h | h)
    · have p := Joint51.is51 i h
      unfold Phase at hp
      omega
    · have p := familyPhase h
      unfold Phase at hp
      omega

theorem jRetained (rem : R23Label205.RemainingR23) (w : Nat) : Transfer (j w) :=
  retained rem (liveJ w) (by unfold Phase j; omega)
theorem zRetained (rem : R23Label205.RemainingR23) (w : Nat) : Transfer (z w) :=
  retained rem (liveZ w) (by unfold Phase z; omega)
theorem dRetained (rem : R23Label205.RemainingR23) (w : Nat) : Transfer (d w) :=
  retained rem (liveD w) (by unfold Phase d; omega)

theorem priceJ (w : Nat) : NewDown (a w) (j w) :=
  AutoRank.sound weights522
    ⟨47110604851,231928233984,3726522453,18345885696⟩
    (by decide +kernel) w

/-- No call to `Transfer b` from the removed residual: use the retained z. -/
theorem debtFromRetained (rem : R23Label205.RemainingR23) (w : Nat) :
    R23Label205.Debt w := by
  intro hx
  have hxj := (P53Three.meeting (R23EvenRule.prefixX w) (jX w)).mp hx
  have hyj := jRetained rem w hxj
  have hxb := (P53Three.meeting (jY w) (bX w)).mp hyj
  have hb : Transfer (b w) := (transferBiffZ w).mpr (zRetained rem w)
  exact hb hxb

theorem restore (rem : R23Label205.RemainingR23) :
    CollatzResidualBase0Rank0P53Phase51.Remaining0 :=
  R23Label205.restoreOfDebt (debtFromRetained rem) rem

theorem residual_iff :
    CollatzResidualBase0Rank0P53Phase51.Remaining0 ↔ R23Label205.RemainingR23 :=
  ⟨R23Label205.oldToNew,restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ R23Label205.RemainingR23 :=
  CollatzResidualBase0Rank0P53Phase51.convergence_iff_remaining.trans residual_iff

/-- The retained d is a separate direct check of the same restoration. -/
theorem directFromD (rem : R23Label205.RemainingR23) (w : Nat) : Transfer (a w) :=
  (transferAiffD w).mpr (dRetained rem w)

private theorem affineWeightOne (base slope t : Nat)
    (hh : AutoRank.high weights522 base slope = 1) :
    AutoRank.wt weights522 (base+slope*t) = 1 := by
  have hu := AutoRank.upper weights522 base slope t
  have hl : 1 ≤ AutoRank.wt weights522 (base+slope*t) := AutoRank.baseBound _ _
  omega

private theorem affineRankOne (base slope t : Nat)
    (hh : AutoRank.high weights522 base slope = 1) :
    P53Balance.newRank (base+slope*t) = 2*(base+slope*t)+1 := by
  unfold P53Balance.newRank AutoRank.rank
  rw [affineWeightOne base slope t hh]
  omega

theorem rankA (w : Nat) : P53Balance.newRank (a w)=2*(a w)+1 := by
  change P53Balance.newRank (47110604851+231928233984*w) =
    2*(47110604851+231928233984*w)+1
  exact affineRankOne _ _ w (by decide +kernel)

theorem rankJ (w : Nat) : P53Balance.newRank (j w)=2*(j w)+1 := by
  change P53Balance.newRank (3726522453+18345885696*w) =
    2*(3726522453+18345885696*w)+1
  exact affineRankOne _ _ w (by decide +kernel)

theorem rankZ (w : Nat) : P53Balance.newRank (z w)=2*(z w)+1 := by
  change P53Balance.newRank (12577013281+61917364224*w) =
    2*(12577013281+61917364224*w)+1
  exact affineRankOne _ _ w (by decide +kernel)

theorem rankD (w : Nat) : P53Balance.newRank (d w)=2*(d w)+1 := by
  change P53Balance.newRank (44718269451+220150628352*w) =
    2*(44718269451+220150628352*w)+1
  exact affineRankOne _ _ w (by decide +kernel)

theorem rankJLess (w : Nat) : P53Balance.newRank (j w)<P53Balance.newRank (a w) := by
  rw [rankJ,rankA]
  unfold j a R23EvenRule.a
  omega

theorem rankZLess (w : Nat) : P53Balance.newRank (z w)<P53Balance.newRank (a w) := by
  rw [rankZ,rankA]
  unfold z a R23EvenRule.a
  omega

theorem rankDLess (w : Nat) : P53Balance.newRank (d w)<P53Balance.newRank (a w) := by
  rw [rankD,rankA]
  unfold d a R23EvenRule.a
  omega

private theorem incomingOfRank {p q r : Nat} (h : NewDown p q)
    (hr : P53Balance.newRank r ≤ P53Balance.newRank q) : NewDown p r := by
  unfold NewDown at *
  omega

/-- A prior origin that could pay a can still pay each retained replacement. -/
theorem incomingJ (p w : Nat) (h : NewDown p (a w)) : NewDown p (j w) :=
  incomingOfRank h (Nat.le_of_lt (rankJLess w))

theorem incomingZ (p w : Nat) (h : NewDown p (a w)) : NewDown p (z w) :=
  incomingOfRank h (Nat.le_of_lt (rankZLess w))

theorem incomingD (p w : Nat) (h : NewDown p (a w)) : NewDown p (d w) :=
  incomingOfRank h (Nat.le_of_lt (rankDLess w))

theorem notLocalPriceZ (w : Nat) : ¬NewDown (a w) (z w) := by
  unfold NewDown
  rw [rankZ,rankA]
  unfold z a R23EvenRule.a
  omega

theorem notLocalPriceD (w : Nat) : ¬NewDown (a w) (d w) := by
  unfold NewDown
  rw [rankD,rankA]
  unfold d a R23EvenRule.a
  omega

end R23Label205Closure
