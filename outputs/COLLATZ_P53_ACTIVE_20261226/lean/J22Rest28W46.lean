import J22Rest28RankedUnion
namespace J22Rest28W46
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Proposed (i : Nat) : Prop := ∃ t, i=a (46+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (46+512*t))) :
    Transfer (a (46+512*t)) := by
  rw [show a (46+512*t)=8625894057365878434813+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (46+512*t)=114105940025889445+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 14605560323313849073 161919374795459002368 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 65725021454912320831 728637186579565510656 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 295762596547105443741 3278867339608044797952 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 1402133791038129511009 15544259980364064227328 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 87633361939883094433 971516248772754014208 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T6 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 116844482586510792571 1295354998363672018944 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 8625894057365878434813 95627921278110315577344 6161720761398030073 68309736241834266624 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨114105940025889445,1264995115589523456⟩) 3 (xp ⟨14605560323313849073,161919374795459002368⟩) 10 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨14605560323313849073,161919374795459002368⟩) 9 (xp ⟨65725021454912320831,728637186579565510656⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨65725021454912320831,728637186579565510656⟩) 10 (xp ⟨295762596547105443741,3278867339608044797952⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨295762596547105443741,3278867339608044797952⟩) 16 (xp ⟨1402133791038129511009,15544259980364064227328⟩) 23 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨1402133791038129511009,15544259980364064227328⟩) 23 (xp ⟨87633361939883094433,971516248772754014208⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨87633361939883094433,971516248772754014208⟩) 17 (xp ⟨116844482586510792571,1295354998363672018944⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨116844482586510792571,1295354998363672018944⟩) 21 (xp ⟨6161720761398030073,68309736241834266624⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨6161720761398030073,68309736241834266624⟩) 11 (yp ⟨114105940025889445,1264995115589523456⟩) 10 (by decide +kernel) t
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
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(46+512*t)) = a (46+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(46+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W46
