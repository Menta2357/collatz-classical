import J22Rest28W354Phase1431Core
namespace J22Rest28W354Book59CRT
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Guard (z : Nat) : Prop := z%128=59 ∧ J22Rest28W354Phase1431Core.Guardz59 (z/128)
theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  have hz : z=59+128*(z/128) := by have h := hg.1; omega
  have ia : RankedUnion.Lower Joint1001.Candidate (5708199420859737734212605+12240373923598120393900032*(z/128)) := by
    rw [show 5708199420859737734212605+12240373923598120393900032*(z/128)=66152065451229115149309+95627921278110315577344*z by omega]
    exact ih
  have hP : Transfer (4983851580754548103+7204542494255957808*z) := by
    rw [show 4983851580754548103+7204542494255957808*z=430051858741856058775+922181439264762599424*(z/128) by omega]
    exact J22Rest28W354Phase1431Core.payz59 _ hg.2 ia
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
end J22Rest28W354Book59CRT


namespace J22Rest28W354Book46T44CRT
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
theorem payLeaf (z : Nat) (hg : z%64=44 ∧ J22Rest28W354Phase1431Core.Guardz46t44 (z/64)) (ih : RankedUnion.Lower Joint1001.Candidate (4465036444244303631707133+12240373923598120393900032*z)) : Transfer (24220282054790059723581+66397063627062907158528*z) := by
  have eq : z=44+64*(z/64) := by have h := hg.1; omega
  have ia : RankedUnion.Lower Joint1001.Candidate (543041489082561600963308541+783383931110279705209602048*(z/64)) := by
    rw [show 543041489082561600963308541+783383931110279705209602048*(z/64)=4465036444244303631707133+12240373923598120393900032*z by omega]
    exact ih
  have hP : Transfer (1277241436483069555735+3501407652208395494688*z) := by
    rw [show 1277241436483069555735+3501407652208395494688*z=155339178133652471322007+224090089741337311660032*(z/64) by omega]
    exact J22Rest28W354Phase1431Core.payz46t44 _ hg.2 ia
  have x := shift_meet (xp ⟨24220282054790059723581,66397063627062907158528⟩) 14 (xp ⟨1277241436483069555735,3501407652208395494688⟩) 5 (by decide +kernel) z
  have y := shift_meet (yp ⟨1277241436483069555735,3501407652208395494688⟩) 3 (yp ⟨24220282054790059723581,66397063627062907158528⟩) 12 (by decide +kernel) z
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (hP (x hx))
theorem payJ (t : Nat) (hg : t%64=44 ∧ J22Rest28W354Phase1431Core.Guardz46t44 (t/64)) (ih : RankedUnion.Lower Joint1001.Candidate (4465036444244303631707133+12240373923598120393900032*t)) : Transfer (336392806316528607271+922181439264762599424*t) := by
  have T1 := J22Rest28RankedCore.pay 4465036444244303631707133 12240373923598120393900032 24220282054790059723585 66397063627062907158528 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 4465036444244303631707133 12240373923598120393900032 193762256438320477788685 531176509016503257268224 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := payLeaf t hg ih
  have T4 := J22Rest28RankedCore.pay 4465036444244303631707133 12240373923598120393900032 516699350502187940769721 1416470690710675352715264 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨336392806316528607271,922181439264762599424⟩) 6 (xp ⟨24220282054790059723585,66397063627062907158528⟩) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨24220282054790059723585,66397063627062907158528⟩) 0 (xp ⟨193762256438320477788685,531176509016503257268224⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨193762256438320477788685,531176509016503257268224⟩) 17 (xp ⟨24220282054790059723581,66397063627062907158528⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨24220282054790059723581,66397063627062907158528⟩) 12 (xp ⟨516699350502187940769721,1416470690710675352715264⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨516699350502187940769721,1416470690710675352715264⟩) 18 (yp ⟨336392806316528607271,922181439264762599424⟩) 9 (by decide +kernel) t
  rw [yp_at,yp_at] at H4
  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))
def Guard (z : Nat) : Prop := z%128=46 ∧ ((z/128)%64=44 ∧ J22Rest28W354Phase1431Core.Guardz46t44 ((z/128)/64))
theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  have hz : z=46+128*(z/128) := by have h := hg.1; omega
  have ia : RankedUnion.Lower Joint1001.Candidate (4465036444244303631707133+12240373923598120393900032*(z/128)) := by
    rw [show 4465036444244303631707133+12240373923598120393900032*(z/128)=66152065451229115149309+95627921278110315577344*z by omega]
    exact ih
  have hP : Transfer (4983851580754548103+7204542494255957808*z) := by
    rw [show 4983851580754548103+7204542494255957808*z=336392806316528607271+922181439264762599424*(z/128) by omega]
    exact payJ _ hg.2 ia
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
end J22Rest28W354Book46T44CRT


