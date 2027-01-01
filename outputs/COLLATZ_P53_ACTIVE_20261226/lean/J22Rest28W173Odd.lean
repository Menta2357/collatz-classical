import J22Rest28RankedUnion
namespace J22Rest28W173Odd
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Proposed (i : Nat) : Prop := ∃ t, i=a (173+512*(1+2*t))
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*(1+2*t)))) :
    Transfer (a (173+512*(1+2*t))) := by
  rw [show a (173+512*(1+2*t))=127974022371257463696381+191255842556220631154688*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (173+512*(1+2*t))=1692879140927657977+2529990231179046912*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 127974022371257463696381 191255842556220631154688 40629099382263791473 60719765548297125888 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 127974022371257463696381 191255842556220631154688 1234108893736262666013 1844362878529525198848 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 127974022371257463696381 191255842556220631154688 975098385174330995367 1457274373159131021312 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 127974022371257463696381 191255842556220631154688 40629099382263791467 60719765548297125888 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨1692879140927657977,2529990231179046912⟩) 11 (xp ⟨40629099382263791473,60719765548297125888⟩) 14 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨40629099382263791473,60719765548297125888⟩) 15 (xp ⟨1234108893736262666013,1844362878529525198848⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨1234108893736262666013,1844362878529525198848⟩) 11 (xp ⟨975098385174330995367,1457274373159131021312⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨975098385174330995367,1457274373159131021312⟩) 17 (xp ⟨40629099382263791467,60719765548297125888⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨40629099382263791467,60719765548297125888⟩) 14 (yp ⟨1692879140927657977,2529990231179046912⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H4

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))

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
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*(1+2*t))) = a (173+512*(1+2*t)) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*(1+2*t)))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W173Odd
