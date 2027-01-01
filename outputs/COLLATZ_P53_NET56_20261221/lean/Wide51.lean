import Dual51
import Stress51EvenRepairs

namespace Wide51
open TerrasClock VecinosResiduals CollatzCharacterBridge.CoberturaInverted
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
open P53Balance (Live NewDown weights522)
open Dual51
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

-- Adapt the admission proof of Nexo51R15Total to the wider dyadic supports.

theorem actual {i : Nat} (res : i%2048=51 ∨ i%1024=247 ∨ i%2048=1153 ∨ i%2048=171 ∨ i%256=135 ∨ i%2048=1045 ∨ i%2048=1233)
    (hs : P53Three.Safe i) : Live i := by
  have hu : P53Three.U i := by
    apply P53Three.uOfSafe hs
    · rintro ⟨_,_,h,c,pre,entry,odd,phase⟩
      cases pre <;> try omega
      rename_i q
      have hm : (51+81*q)%16=4 := by omega
      rcases h with _|_|_|k
      · rw [show (2:Nat)^0=1 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1)=2 by decide] at entry
        omega
      · rw [show (2:Nat)^(0+1+1)=4 by decide] at entry
        rw [show (3:Nat)^(0+1+1)=9 by decide] at phase
        omega
      · have he : 2^(k+1+1+1)*c = 8*(2^k*c) := by
          rw [show k+1+1+1=k+3 by omega, Nat.pow_add, show (2:Nat)^3=8 by decide]
          ac_rfl
        rw [he] at entry
        omega
    · rintro ⟨_,_,_,_,_,rowBank,_,_,_⟩
      cases rowBank <;> unfold A11Favorable.a at res <;> omega
  refine ⟨(P53Local521.liveSpec i).mpr ⟨hu.1,?_⟩,by unfold P53Local521.Target; omega⟩
  rintro ((((((((((old | (seven | e199)) | h13) | (h21 | h25)) | prev) | mid) | last) | ph29) | both) | ph43) | ph49)
  · exact PhaseSeven.avoidsParent hu (by omega) (by omega) (by omega) old
  · omega
  · unfold P53E199.Family at e199
    omega
  · omega
  · omega
  · omega
  · exact (by unfold P53Local322.Target; omega : ¬P53Local322.Target i) prev
  · exact (by unfold Holdout37.Target; omega : ¬Holdout37.Target i) mid
  · exact (by unfold CollatzResidualBase0Rank0P53Phase39_677.Added; omega :
      ¬CollatzResidualBase0Rank0P53Phase39_677.Added i) last
  · exact (by unfold P53Local29.Target; omega : ¬P53Local29.Target i) ph29
  · exact (by unfold P53Local376.Target; omega : ¬P53Local376.Target i) both
  · exact (by unfold P53Local43.Target; omega : ¬P53Local43.Target i) ph43
  · exact (by unfold P53Local49.Target; omega : ¬P53Local49.Target i) ph49





def a (w : Nat) := 2013448243+4294967296*w
def c (w : Nat) := 318533803+679477248*w
def d (w : Nat) := 63778695+136048896*w
def b (w : Nat) := 9448695+20155392*w
def f (w : Nat) := 238900353+509607936*w
def K (w : Nat) := 20179978+43046721*w

theorem aX15 (w : Nat) : Path (X (a w)) 15 (403144346+859963392*w) 7 3031 "OOEOOOOEOEEEEEE" := by
  have book : Path 6040344731 15 403144346 7 3031 "OOEOOOOEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (a w) = 6040344731+12884901888*w by unfold X a; omega]
  exact liftAffine (z:=393216) book (by decide) (by decide) w

theorem cX6 (w : Nat) : Path (X (c w)) 6 (403144346+859963392*w) 3 47 "OOEEEO" := by
  have book : Path 955601411 6 403144346 3 47 "OOEEEO" := by unfold Path; decide +kernel
  rw [show X (c w) = 955601411+2038431744*w by unfold X c; omega]
  exact liftAffine (z:=31850496) book (by decide) (by decide) w

theorem cY20 (w : Nat) : Path (Y (c w)) 20 (161439824+344373768*w) 9 1696841 "OEEOOEOEEEOOEEEEOOEO" := by
  have book : Path 8600412701 20 161439824 9 1696841 "OEEOOEOEEEOOEEEEOOEO" := by unfold Path; decide +kernel
  rw [show Y (c w) = 8600412701+18345885696*w by unfold Y c; omega]
  exact liftAffine (z:=17496) book (by decide) (by decide) w

theorem dX5 (w : Nat) : Path (X (d w)) 5 (161439824+344373768*w) 3 19 "OOOEE" := by
  have book : Path 191336087 5 161439824 3 19 "OOOEE" := by unfold Path; decide +kernel
  rw [show X (d w) = 191336087+408146688*w by unfold X d; omega]
  exact liftAffine (z:=12754584) book (by decide) (by decide) w

theorem aX22 (w : Nat) : Path (X (a w)) 22 (28346087+60466176*w) 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by
  have book : Path 6040344731 22 28346087 9 748175 "OOEOOOOEOEEEEEEEOEEOEE" := by unfold Path; decide +kernel
  rw [show X (a w) = 6040344731+12884901888*w by unfold X a; omega]
  exact liftAffine (z:=3072) book (by decide) (by decide) w

theorem bX0 (w : Nat) : Path (X (b w)) 0 (28346087+60466176*w) 0 0 "" := by
  have book : Path 28346087 0 28346087 0 0 "" := by unfold Path; decide +kernel
  rw [show X (b w) = 28346087+60466176*w by unfold X b; omega]
  exact liftAffine (z:=60466176) book (by decide) (by decide) w

theorem bY0 (w : Nat) : Path (Y (b w)) 0 (255114785+544195584*w) 0 0 "" := by
  have book : Path 255114785 0 255114785 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (b w) = 255114785+544195584*w by unfold Y b; omega]
  exact liftAffine (z:=544195584) book (by decide) (by decide) w

theorem fX11 (w : Nat) : Path (X (f w)) 11 (255114785+544195584*w) 6 6211 "OEEEOEOOOEO" := by
  have book : Path 716701061 11 255114785 6 6211 "OEEEOEOOOEO" := by unfold Path; decide +kernel
  rw [show X (f w) = 716701061+1528823808*w by unfold X f; omega]
  exact liftAffine (z:=746496) book (by decide) (by decide) w

theorem aY29 (w : Nat) : Path (Y (a w)) 29 (161439823+344373768*w) 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEE" := by
  have book : Path 54363102581 29 161439823 13 210880913 "OEEEEOOEEEOOOEOEEOOEOOOEEOEEE" := by unfold Path; decide +kernel
  rw [show Y (a w) = 54363102581+115964116992*w by unfold Y a; omega]
  exact liftAffine (z:=216) book (by decide) (by decide) w

theorem dY5 (w : Nat) : Path (Y (d w)) 5 (484319471+1033121304*w) 2 7 "OEOEE" := by
  have book : Path 1722024785 5 484319471 2 7 "OEOEE" := by unfold Path; decide +kernel
  rw [show Y (d w) = 1722024785+3673320192*w by unfold Y d; omega]
  exact liftAffine (z:=114791256) book (by decide) (by decide) w

theorem fY21 (w : Nat) : Path (Y (f w)) 21 (181619801+387420489*w) 10 229753 "OOOOEOEEEOEOOOOEEEEEE" := by
  have book : Path 6450309551 21 181619801 10 229753 "OOOOEOEEEOEOOOOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (f w) = 6450309551+13759414272*w by unfold Y f; omega]
  exact liftAffine (z:=6561) book (by decide) (by decide) w

theorem leaf_c (w : Nat) : Leaf (a w) (c w) := by
  refine ⟨actual (by unfold c; omega)
      (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_, by unfold c; omega, ?_⟩
  · have H := addedPhase h
    unfold c at H
    omega
  · exact AutoRank.sound weights522 ⟨2013448243,4294967296,318533803,679477248⟩ (by decide +kernel) w

theorem leaf_d (w : Nat) : Leaf (a w) (d w) := by
  refine ⟨actual (by unfold d; omega)
      (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_, by unfold d; omega, ?_⟩
  · have H := addedPhase h
    unfold d at H
    omega
  · exact AutoRank.sound weights522 ⟨2013448243,4294967296,63778695,136048896⟩ (by decide +kernel) w

theorem leaf_b (w : Nat) : Leaf (a w) (b w) := by
  refine ⟨actual (by unfold b; omega)
      (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_, by unfold b; omega, ?_⟩
  · have H := addedPhase h
    unfold b at H
    omega
  · exact AutoRank.sound weights522 ⟨2013448243,4294967296,9448695,20155392⟩ (by decide +kernel) w

theorem leaf_f (w : Nat) : Leaf (a w) (f w) := by
  refine ⟨actual (by unfold f; omega)
      (P53Three.affineSafe _ _ w (by unfold P53Three.AffineSafe; decide +kernel)),
    fun h => ?_, by unfold f; omega, ?_⟩
  · have H := addedPhase h
    unfold f at H
    omega
  · exact AutoRank.sound weights522 ⟨2013448243,4294967296,238900353,509607936⟩ (by decide +kernel) w

/-- Strictly stronger than covering just the original w = 24 mod 27. -/
theorem pays (w : Nat) (ih : IH (a w)) : Transfer (a w) := by
  intro hx
  apply (pathConv (aY29 w)).mpr
  rw [show 161439823+344373768*w=8*K w-1 by unfold K; omega]
  apply dual (by unfold K; omega)
  · have cx := (P53Three.meeting (aX15 w) (cX6 w)).mp hx
    have cy := ih _ (leaf_c w) cx
    have dx := (P53Three.meeting (cY20 w) (dX5 w)).mp cy
    have dy := (pathConv (dY5 w)).mp (ih _ (leaf_d w) dx)
    rw [show 24*K w-1=484319471+1033121304*w by unfold K; omega]
    exact dy
  · have bx := (P53Three.meeting (aX22 w) (bX0 w)).mp hx
    have by' := ih _ (leaf_b w) bx
    have fx := (P53Three.meeting (bY0 w) (fX11 w)).mp by'
    have fy := (pathConv (fY21 w)).mp (ih _ (leaf_f w) fx)
    rw [show 9*K w-1=181619801+387420489*w by unfold K; omega]
    exact fy

def Wide (i : Nat) : Prop := ∃ w, i = a w

theorem wide_iff (i : Nat) : Wide i ↔ i%4294967296=2013448243 := by
  constructor
  · rintro ⟨w,rfl⟩
    unfold a; omega
  · intro hm
    exact ⟨i/4294967296,by unfold a; omega⟩

theorem embeds (v : Nat) : Nexo51R15Total.a v = a (24+27*v) := by
  unfold a Nexo51R15Total.a Nexo51R15Adaptive.a; omega

theorem old_iff (w : Nat) : Nexo51R15Total.AddedTotal (a w) ↔ w%27=24 := by
  constructor
  · rintro ⟨v,hv⟩
    rw [embeds] at hv; unfold a at hv; omega
  · intro h
    exact ⟨w/27,by rw [embeds]; unfold a; omega⟩

theorem liveOfTernary (w : Nat) (h : a w%3≠2) (g : a w%54≠9) : Live (a w) := by
  apply actual (by unfold a; omega)
  unfold P53Three.Safe
  unfold a at *
  repeat' first | constructor | omega

theorem newWitness (t : Nat) :
    Live (a (27*t)) ∧ ¬R107Adaptive.Added135 (a (27*t)) ∧
    ¬Nexo51R15Total.AddedTotal (a (27*t)) ∧ ¬Nexo51EightCuts.Covered (a (27*t)) := by
  refine ⟨liveOfTernary _ (by unfold a; omega) (by unfold a; omega), ?_, ?_, ?_⟩
  · intro h
    have hp := addedPhase h
    unfold a at hp; omega
  · rw [old_iff]; omega
  · rintro (⟨v,he⟩|⟨v,he⟩|⟨v,he⟩|⟨v,he⟩|⟨v,he⟩|⟨v,he⟩|⟨v,he⟩|⟨v,he⟩)
    all_goals simp only [a, Nexo51Shadow.a, Nexo51Expand205.a, Nexo51Expand27.a,
      Nexo51R15.a, Nexo51TerminalRepair.R7.a, Nexo51TerminalRepair.R11.a,
      Nexo51TerminalRepair.R23.a, Nexo51TerminalRepair.R31.a] at he <;> omega

theorem residual_iff : CollatzResidualBase0Rank0R107Added135.Remaining0 ↔ Rest Wide := by
  apply combine
  · rintro i ⟨w,rfl⟩; unfold a; omega
  · rintro i ⟨w,rfl⟩; exact pays w

theorem convergence_iff : (∀ n : Nat, 0<n → Converges n) ↔ Rest Wide :=
  CollatzResidualBase0Rank0R107Added135.convergence_iff_remaining.trans residual_iff

end Wide51
