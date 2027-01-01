import J22Rest28W221Pay
namespace J22Rest28W221Full
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Proposed (i : Nat) : Prop := ∃ t, i=a (221+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (221+512*t))) :
    Transfer (a (221+512*t)) := by
  rw [show a (221+512*t)=41311218712969990204413+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (221+512*t)=546477317424652345+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 4918295856821871121 11384956040305711104 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 559592773042844003179 1295354998363672018944 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 59019550281862453459 136619472483668533248 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28W221Pay.pay t ih
  have T5 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 819715976136978519 1897492673384285184 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T6 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 922180473154100833 2134679257557320832 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 41311218712969990204413 95627921278110315577344 34974548315177750137 80959687397729501184 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨546477317424652345,1264995115589523456⟩) 8 (xp ⟨4918295856821871121,11384956040305711104⟩) 8 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨4918295856821871121,11384956040305711104⟩) 7 (xp ⟨559592773042844003179,1295354998363672018944⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨559592773042844003179,1295354998363672018944⟩) 19 (xp ⟨59019550281862453459,136619472483668533248⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨59019550281862453459,136619472483668533248⟩) 7 (xp ⟨5533082838924605011,12808075545343924992⟩) 2 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨5533082838924605011,12808075545343924992⟩) 7 (xp ⟨819715976136978519,1897492673384285184⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨819715976136978519,1897492673384285184⟩) 9 (xp ⟨922180473154100833,2134679257557320832⟩) 6 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨922180473154100833,2134679257557320832⟩) 0 (xp ⟨34974548315177750137,80959687397729501184⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨34974548315177750137,80959687397729501184⟩) 16 (yp ⟨546477317424652345,1264995115589523456⟩) 10 (by decide +kernel) t
  rw [yp_at,yp_at] at H7

  exact fun hx => H7 (T7 (H6 (T6 (H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))))))

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨t,rfl⟩ _ _ ih
  exact solve t ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨t,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(221+512*t)) = a (221+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(221+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W221Full
