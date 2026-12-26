import J22Rest28W354Mask
namespace J22Rest28W354Collapse103
open AutoRank P53Balance CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def A (r : Nat) := 66152065451229115149309+95627921278110315577344*r
def C (r : Nat) := 2491925790377274051+3602271247127978904*r
def da := 95627921278110315577344*256
def dc := 7204542494255957808*128
def check (r : Nat) : Bool :=
  J22Rest28RankedCore.leafCore (A r) da (C r) dc &&
  @decide (PortV7ExteriorGuard.Avoids (C r) dc) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 (C r) dc) &&
  decide (J22Rest28RankedCore.LateOK (C r) dc)

def Guard (z : Nat) : Prop := z%8=2 ∧ check (z%256)=true

theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  let r := z%256
  let t := z/256
  have eq : z=r+256*t := by unfold r t; omega
  have hh : check r = true := hg.2
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
  obtain ⟨hc,he,h42,hl⟩ := hh
  have ia : RankedUnion.Lower Joint1001.Candidate (A r+da*t) := by
    rw [show A r+da*t=66152065451229115149309+95627921278110315577344*z by unfold A da; omega]
    exact ih
  have P := J22Rest28RankedCore.pay (A r) da (C r) dc t ia hc
    (PortV7ExteriorGuard.notRemoved _ _ _ he) h42 hl
  have hP : Transfer (2491925790377274051+3602271247127978904*z) := by
    rw [show 2491925790377274051+3602271247127978904*z=C r+dc*t by unfold C dc; omega]
    exact P
  have hz : z=2+8*(z/8) := by have := hg.1; omega
  let q := 151507316947394247+450283905890997363*(z/8)
  have heX : 51+64*q=2491925790377274051+3602271247127978904*z := by unfold q; omega
  have heY : 103+128*q=4983851580754548103+7204542494255957808*z := by unfold q; omega
  have hJ := GapSevenExit103.collapse q
  rw [heX,heY] at hJ
  have j := hJ hP
  have x := shift_meet (xp ⟨94508592938752912189,136619472483668533248⟩) 13 (xp ⟨4983851580754548103,7204542494255957808⟩) 4 (by decide +kernel) z
  have y := shift_meet (yp ⟨4983851580754548103,7204542494255957808⟩) 4 (yp ⟨94508592938752912189,136619472483668533248⟩) 13 (by decide +kernel) z
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (j (x hx))
def Proposed (i : Nat) : Prop := ∃ t, Guard t ∧ i=a (354+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat) (hg : Guard t)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (354+512*t))) :
    Transfer (a (354+512*t)) := by
  rw [show a (354+512*t)=66152065451229115149309+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (354+512*t)=875079564247712149+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 112010184223707155185 161919374795459002368 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 504045829006682198335 728637186579565510656 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 336030552671121465555 485758124386377007104 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := pay t hg ih
  have T5 := J22Rest28RankedCore.pay 66152065451229115149309 95627921278110315577344 168015276335560732779 242879062193188503552 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨875079564247712149,1264995115589523456⟩) 11 (xp ⟨112010184223707155185,161919374795459002368⟩) 18 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨112010184223707155185,161919374795459002368⟩) 18 (xp ⟨504045829006682198335,728637186579565510656⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨504045829006682198335,728637186579565510656⟩) 17 (xp ⟨336030552671121465555,485758124386377007104⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨336030552671121465555,485758124386377007104⟩) 18 (xp ⟨94508592938752912189,136619472483668533248⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨94508592938752912189,136619472483668533248⟩) 13 (xp ⟨168015276335560732779,242879062193188503552⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨168015276335560732779,242879062193188503552⟩) 17 (yp ⟨875079564247712149,1264995115589523456⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H5

  exact fun hx => H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨t,hg,rfl⟩ _ _ ih
  exact solve t hg ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨t,hg,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(354+512*t)) = a (354+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(354+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,hg,rfl⟩⟩
end J22Rest28W354Collapse103
