import J22Rest28W173Union26
namespace J22Rest28W173TwoCenter
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
theorem payC (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*(106+2048*t)))) :
    Transfer (613586800449843309314+11817250826203334794572*t) := by
  rw [show a (173+512*(106+2048*t))=10168905756572840599317501+195845982777569926302400512*t by unfold a; omega] at ih
  have P := J22Rest28RankedCore.pay 10168905756572840599317501 195845982777569926302400512
    29055751116010766105343 559593359293106312183808 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have Q := J22Rest28RankedCore.pay 10168905756572840599317501 195845982777569926302400512
    294189480049609006816605 5665882762842701410861056 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨613586800449843309314,11817250826203334794572⟩) 1
    (xp ⟨29055751116010766105343,559593359293106312183808⟩) 24 (by decide +kernel) t
  have H1 := shift_meet (yp ⟨29055751116010766105343,559593359293106312183808⟩) 3
    (xp ⟨294189480049609006816605,5665882762842701410861056⟩) 0 (by decide +kernel) t
  have H2 := shift_meet (yp ⟨294189480049609006816605,5665882762842701410861056⟩) 21
    (yp ⟨613586800449843309314,11817250826203334794572⟩) 1 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  rw [yp_at,xp_at] at H1
  rw [yp_at,yp_at] at H2
  exact fun hx => H2 (Q (H1 (P (H0 hx))))
theorem bridge (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*(106+2048*t)))) :
    J22Rest28W173H1Direct.Bridge (106+2048*t) := by
  unfold J22Rest28W173H1Direct.Bridge
  have H0 := shift_meet (yp ⟨3228416790667862900593,62177039921456256909312⟩) 23
    (xp ⟨613586800449843309314,11817250826203334794572⟩) 0 (by decide +kernel) t
  have H1 := shift_meet (yp ⟨613586800449843309314,11817250826203334794572⟩) 0
    (xp ⟨98063160016536335605533,1888627587614233803620352⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at H0 H1
  rw [show 10269216608115228529+30359882774148562944*(106+2048*t)=3228416790667862900593+62177039921456256909312*t by omega,
      show 311927454471500066589+922181439264762599424*(106+2048*t)=98063160016536335605533+1888627587614233803620352*t by omega]
  exact fun hx => H1 (payC t ih (H0 hx))
private theorem historical (z : Nat) (hz : J22Rest28W173H1Direct.Bridge z)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*z))) :
    Transfer (a (173+512*z)) := by
  rw [show a (173+512*z)=32346101093147148119037+95627921278110315577344*z by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (173+512*z)=427884025338134521+1264995115589523456*z by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 10269216608115228529 30359882774148562944 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 311927454471500066589 922181439264762599424 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 246461198594765484711 728637186579565510656 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 10269216608115228523 30359882774148562944 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨427884025338134521,1264995115589523456⟩) 11 (xp ⟨10269216608115228529,30359882774148562944⟩) 14 (by decide +kernel) z
  rw [xp_at,xp_at] at H0
  have H2 := shift_meet (yp ⟨311927454471500066589,922181439264762599424⟩) 11 (xp ⟨246461198594765484711,728637186579565510656⟩) 17 (by decide +kernel) z
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨246461198594765484711,728637186579565510656⟩) 17 (xp ⟨10269216608115228523,30359882774148562944⟩) 14 (by decide +kernel) z
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨10269216608115228523,30359882774148562944⟩) 14 (yp ⟨427884025338134521,1264995115589523456⟩) 11 (by decide +kernel) z
  rw [yp_at,yp_at] at H4

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (hz (T1 (H0 hx))))))))



def Proposed (i : Nat) : Prop := ∃ t, i=a (173+512*(106+2048*t))
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i
theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨t,rfl⟩ _ _ ih
  exact historical _ (bridge t ih) ih
theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  rintro ⟨t,rfl⟩
  have e : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*(106+2048*t))) = a (173+512*(106+2048*t)) := by
    unfold JointGate92V7Last22Guard.edge22 a
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*(106+2048*t)))
  rw [e] at live
  exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W173TwoCenter
