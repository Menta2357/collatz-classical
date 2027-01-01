import J22Rest28W354Union29995
namespace J22Rest28W354Book59Last
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
theorem payEarly (t : Nat) (ih : RankedUnion.Lower Joint1001.Candidate (30188947268055978522012669+48961495694392481575600128*t)) : Transfer (291125086370736800975875+472156896903558450905088*t) := by
  have T := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 3446479800011083583917083 5589622068988418728132608 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have x := shift_meet (xp ⟨291125086370736800975875,472156896903558450905088⟩) 4 (xp ⟨3446479800011083583917083,5589622068988418728132608⟩) 25 (by decide +kernel) t
  have y := shift_meet (yp ⟨3446479800011083583917083,5589622068988418728132608⟩) 25 (yp ⟨291125086370736800975875,472156896903558450905088⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at x
  rw [yp_at,yp_at] at y
  exact fun hx => y (T (x hx))
theorem payJ2 (t : Nat) (ih : RankedUnion.Lower Joint1001.Candidate (30188947268055978522012669+48961495694392481575600128*t)) : Transfer (2274414737271381257623+3688725757059050397696*t) := by
  have T1 := payEarly t ih
  have T2 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 138170695289236411400659 224090089741337311660032 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 163757861083539450548913 265588254508251628634112 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 1310062888668315604391305 2124706036066013029072896 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 552682781156945645602581 896360358965349246640128 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T6 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 276341390578472822801289 448180179482674623320064 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 30188947268055978522012669 48961495694392481575600128 436687629556105201463763 708235345355337676357632 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨2274414737271381257623,3688725757059050397696⟩) 13 (xp ⟨291125086370736800975875,472156896903558450905088⟩) 20 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨291125086370736800975875,472156896903558450905088⟩) 20 (xp ⟨138170695289236411400659,224090089741337311660032⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨138170695289236411400659,224090089741337311660032⟩) 11 (xp ⟨163757861083539450548913,265588254508251628634112⟩) 16 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨163757861083539450548913,265588254508251628634112⟩) 16 (xp ⟨1310062888668315604391305,2124706036066013029072896⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨1310062888668315604391305,2124706036066013029072896⟩) 19 (xp ⟨552682781156945645602581,896360358965349246640128⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨552682781156945645602581,896360358965349246640128⟩) 13 (xp ⟨276341390578472822801289,448180179482674623320064⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨276341390578472822801289,448180179482674623320064⟩) 12 (xp ⟨436687629556105201463763,708235345355337676357632⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨436687629556105201463763,708235345355337676357632⟩) 19 (yp ⟨2274414737271381257623,3688725757059050397696⟩) 13 (by decide +kernel) t
  rw [yp_at,yp_at] at H7
  exact fun hx => H7 (T7 (H6 (T6 (H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))))))
theorem payJ (z : Nat) (hg : z%4=2) (ih : RankedUnion.Lower Joint1001.Candidate (5708199420859737734212605+12240373923598120393900032*z)) : Transfer (430051858741856058775+922181439264762599424*z) := by
  have eq : z=2+4*(z/4) := by omega
  rw [show 5708199420859737734212605+12240373923598120393900032*z=30188947268055978522012669+48961495694392481575600128*(z/4) by omega] at ih
  rw [show 430051858741856058775+922181439264762599424*z=2274414737271381257623+3688725757059050397696*(z/4) by omega]
  exact payJ2 _ ih
def Guard (z : Nat) : Prop := z%128=59 ∧ (z/128)%4=2
theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  have hz : z=59+128*(z/128) := by have h := hg.1; omega
  have ia : RankedUnion.Lower Joint1001.Candidate (5708199420859737734212605+12240373923598120393900032*(z/128)) := by
    rw [show 5708199420859737734212605+12240373923598120393900032*(z/128)=66152065451229115149309+95627921278110315577344*z by omega]
    exact ih
  have hP : Transfer (4983851580754548103+7204542494255957808*z) := by
    rw [show 4983851580754548103+7204542494255957808*z=430051858741856058775+922181439264762599424*(z/128) by omega]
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
end J22Rest28W354Book59Last
