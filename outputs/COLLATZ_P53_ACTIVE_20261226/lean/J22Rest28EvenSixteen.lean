import J22Rest28RankedUnion489
namespace J22Rest28EvenSixteen
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b da db)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def p (w : Nat) : Nat := 807173528254573+4392344151352512*w
def pd : Nat := 2248880205492486144
def selected : List Nat := [12,50,76,140,204,208,268,306,316,328,332,354,392,396,416,460]
def checks (r : Nat) : Bool :=
  decide (r%2=0) &&
  J22Rest28RankedCore.leafCore (a r) da (p r) pd &&
  @decide (PortV7ExteriorGuard.Avoids (p r) pd) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 (p r) pd) &&
  decide (J22Rest28RankedCore.LateOK (p r) pd)
theorem checked : selected.all checks=true := by decide +kernel
def Guard (w : Nat) : Prop := w%512 ∈ selected
theorem bridge (w : Nat) (he : w%2=0) (hp : Transfer (p w)) : Transfer (b w) := by
  let t:=w/2
  have e : w=2*t := by unfold t; omega
  have T := shift_meet (xp ⟨11479801290731712,124937789194027008⟩) 9
    (yp ⟨11479801290731712,124937789194027008⟩) 9 (by decide +kernel) t
  have H0 := shift_meet (xp ⟨454035109643197,4941387170271576⟩) 0
    (xp ⟨11479801290731712,124937789194027008⟩) 11 (by decide +kernel) t
  have H1 := shift_meet (yp ⟨11479801290731712,124937789194027008⟩) 14
    (xp ⟨807173528254573,8784688302705024⟩) 7 (by decide +kernel) t
  have H2 := shift_meet (yp ⟨807173528254573,8784688302705024⟩) 4
    (yp ⟨454035109643197,4941387170271576⟩) 0 (by decide +kernel) t
  rw [xp_at,yp_at] at T
  rw [xp_at,xp_at] at H0
  rw [yp_at,xp_at] at H1
  rw [yp_at,yp_at] at H2
  have ep : p w=807173528254573+8784688302705024*t := by unfold p; omega
  have eb : b w=454035109643197+4941387170271576*t := by unfold b; omega
  rw [ep] at hp
  rw [eb]
  exact fun hx => H2 (hp (H1 (T (H0 hx))))
theorem solve (w : Nat) (h : Guard w)
    (ih : RankedUnion.Lower Joint1001.Candidate (a w)) : Transfer (a w) := by
  let r:=w%512
  let t:=w/512
  have eq : w=r+512*t := by unfold r t; omega
  have hc : checks r=true := List.all_eq_true.mp checked _ h
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨he,hl⟩,ho⟩,h42⟩,hlate⟩ := hc
  have ea : a w=a r+da*t := by rw [eq]; unfold a da; omega
  have ep : p w=p r+pd*t := by rw [eq]; unfold p pd; omega
  rw [ea] at ih
  have P := J22Rest28RankedCore.pay (a r) da (p r) pd t ih hl
    (PortV7ExteriorGuard.notRemoved _ _ _ ho) h42 hlate
  rw [←ep] at P
  exact J22EarlyOddSource.route w (bridge w (by omega) P)
def Proposed (i : Nat) : Prop := ∃ w, Guard w ∧ i=a w
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨w,h,rfl⟩ _ _ ih
  exact solve w h ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  rintro ⟨w,h,rfl⟩
  have e : JointGate92V7Last22Guard.edge22 (188+1024*w) = a w := by
    unfold JointGate92V7Last22Guard.edge22 a
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*w)
  rw [e] at live
  exact ⟨live.1,live.2,.inr ⟨w,h,rfl⟩⟩
end J22Rest28EvenSixteen
