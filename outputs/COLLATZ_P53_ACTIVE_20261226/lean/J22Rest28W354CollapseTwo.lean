import J22Rest28W354Union220
namespace J22Rest28W354CollapseTwo
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)

theorem payL26 (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (2552478018682097320160253+24480747847196240787800064*t)) :
    Transfer (96150978215704725555+922181439264762599424*t) := by
  have T1 := J22Rest28RankedCore.pay 2552478018682097320160253 24480747847196240787800064 41537222589184441440229 398382381762377442951168 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 2552478018682097320160253 24480747847196240787800064 5192152823648055180027 49797797720297180368896 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 2552478018682097320160253 24480747847196240787800064 6922870431530740240033 66397063627062907158528 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 2552478018682097320160253 24480747847196240787800064 769207825725637804447 7377451514118100795392 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨96150978215704725555,922181439264762599424⟩) 11 (xp ⟨41537222589184441440229,398382381762377442951168⟩) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨41537222589184441440229,398382381762377442951168⟩) 15 (xp ⟨5192152823648055180027,49797797720297180368896⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨5192152823648055180027,49797797720297180368896⟩) 12 (xp ⟨6922870431530740240033,66397063627062907158528⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨6922870431530740240033,66397063627062907158528⟩) 14 (xp ⟨769207825725637804447,7377451514118100795392⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨769207825725637804447,7377451514118100795392⟩) 14 (yp ⟨96150978215704725555,922181439264762599424⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H4
  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))

theorem payFrom26 (z : Nat) (hz : z%256=26)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (2491925790377274051+3602271247127978904*z) := by
  have eq : z=26+256*(z/256) := by omega
  rw [show 66152065451229115149309+95627921278110315577344*z=2552478018682097320160253+24480747847196240787800064*(z/256) by omega] at ih
  rw [show 2491925790377274051+3602271247127978904*z=96150978215704725555+922181439264762599424*(z/256) by omega]
  exact payL26 _ ih

theorem payL154 (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (14792851942280217714060285+24480747847196240787800064*t)) :
    Transfer (557241697848086025267+922181439264762599424*t) := by
  have T1 := J22Rest28RankedCore.pay 14792851942280217714060285 24480747847196240787800064 240728413470373162915813 398382381762377442951168 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 14792851942280217714060285 24480747847196240787800064 30091051683796645364475 49797797720297180368896 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 14792851942280217714060285 24480747847196240787800064 40121402245062193819297 66397063627062907158528 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 14792851942280217714060285 24480747847196240787800064 4457933582784688202143 7377451514118100795392 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨557241697848086025267,922181439264762599424⟩) 7 (xp ⟨240728413470373162915813,398382381762377442951168⟩) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨240728413470373162915813,398382381762377442951168⟩) 14 (xp ⟨30091051683796645364475,49797797720297180368896⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨30091051683796645364475,49797797720297180368896⟩) 11 (xp ⟨40121402245062193819297,66397063627062907158528⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨40121402245062193819297,66397063627062907158528⟩) 12 (xp ⟨4457933582784688202143,7377451514118100795392⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨4457933582784688202143,7377451514118100795392⟩) 10 (yp ⟨557241697848086025267,922181439264762599424⟩) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at H4
  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))

theorem payFrom154 (z : Nat) (hz : z%256=154)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (2491925790377274051+3602271247127978904*z) := by
  have eq : z=154+256*(z/256) := by omega
  rw [show 66152065451229115149309+95627921278110315577344*z=14792851942280217714060285+24480747847196240787800064*(z/256) by omega] at ih
  rw [show 2491925790377274051+3602271247127978904*z=557241697848086025267+922181439264762599424*(z/256) by omega]
  exact payL154 _ ih

def Guard (z : Nat) : Prop := z%256=26 ∨ z%256=154
theorem pay (z : Nat) (hg : Guard z)
    (ih : RankedUnion.Lower Joint1001.Candidate (66152065451229115149309+95627921278110315577344*z)) :
    Transfer (94508592938752912189+136619472483668533248*z) := by
  have hP : Transfer (2491925790377274051+3602271247127978904*z) := by
    rcases hg with h|h
    · exact payFrom26 z h ih
    · exact payFrom154 z h ih
  have hz : z=2+8*(z/8) := by rcases hg with h|h <;> omega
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
end J22Rest28W354CollapseTwo
