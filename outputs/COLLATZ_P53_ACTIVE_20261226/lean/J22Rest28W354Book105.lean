import J22Rest28W354Leaf851
namespace J22Rest28W354Book105
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
theorem payJ (t : Nat) (ih : RankedUnion.Lower Joint1001.Candidate (10107083799652812250770429+12240373923598120393900032*t)) : Transfer (761460813477630117943+922181439264762599424*t) := by
  have T1 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 292400952375409965290535 354117672677668838178816 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 73100238093852491322631 88529418169417209544704 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 24366746031284163774205 29509806056472403181568 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 146200476187704982645221 177058836338834419089408 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := J22Rest28W354Leaf851.pay t ih
  have T6 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 164475535711168105475869 199191190881188721475584 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 10107083799652812250770429 12240373923598120393900032 1169603809501639861161735 1416470690710675352715264 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨761460813477630117943,922181439264762599424⟩) 9 (xp ⟨292400952375409965290535,354117672677668838178816⟩) 16 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨292400952375409965290535,354117672677668838178816⟩) 18 (xp ⟨73100238093852491322631,88529418169417209544704⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨73100238093852491322631,88529418169417209544704⟩) 16 (xp ⟨24366746031284163774205,29509806056472403181568⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨24366746031284163774205,29509806056472403181568⟩) 16 (xp ⟨146200476187704982645221,177058836338834419089408⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨146200476187704982645221,177058836338834419089408⟩) 14 (xp ⟨104082174942223566746451,126050675479502237808768⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨104082174942223566746451,126050675479502237808768⟩) 7 (xp ⟨164475535711168105475869,199191190881188721475584⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨164475535711168105475869,199191190881188721475584⟩) 9 (xp ⟨1169603809501639861161735,1416470690710675352715264⟩) 15 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨1169603809501639861161735,1416470690710675352715264⟩) 20 (yp ⟨761460813477630117943,922181439264762599424⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H7
  exact fun hx => H7 (T7 (H6 (T6 (H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))))))
def Guard (z : Nat) : Prop := z%128=105
theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  have hz : z=105+128*(z/128) := by unfold Guard at hg; omega
  have ia : RankedUnion.Lower Joint1001.Candidate (10107083799652812250770429+12240373923598120393900032*(z/128)) := by
    rw [show 10107083799652812250770429+12240373923598120393900032*(z/128)=66152065451229115149309+95627921278110315577344*z by omega]
    exact ih
  have hP : Transfer (4983851580754548103+7204542494255957808*z) := by
    rw [show 4983851580754548103+7204542494255957808*z=761460813477630117943+922181439264762599424*(z/128) by omega]
    exact payJ _ ia
  have x := shift_meet (xp ⟨94508592938752912189,136619472483668533248⟩) 13 (xp ⟨4983851580754548103,7204542494255957808⟩) 4 (by decide +kernel) z
  have y := shift_meet (yp ⟨4983851580754548103,7204542494255957808⟩) 4 (yp ⟨94508592938752912189,136619472483668533248⟩) 13 (by decide +kernel) z
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (hP (x hx))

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
end J22Rest28W354Book105

