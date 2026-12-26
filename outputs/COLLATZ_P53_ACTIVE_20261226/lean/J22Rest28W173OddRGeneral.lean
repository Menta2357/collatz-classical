import J22Rest28W173UnionTwoCenter
namespace J22Rest28W173OddRGeneral
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
theorem bridge (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*(10+16*t)))) :
    J22Rest28W173H1Direct.Bridge (10+16*t) := by
  rw [show a (173+512*(10+16*t))=988625313874250303892477+1530046740449765049237504*t by unfold a; omega] at ih
  have P := J22Rest28RankedCore.pay 988625313874250303892477 1530046740449765049237504
    2824812399146407721727 4371823119477393063936 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have Q := J22Rest28RankedCore.pay 988625313874250303892477 1530046740449765049237504
    28601225541357378182493 44264709084708604772352 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  unfold J22Rest28W173H1Direct.Bridge
  have H0 := shift_meet (yp ⟨313868044349600857969,485758124386377007104⟩) 0
    (xp ⟨2824812399146407721727,4371823119477393063936⟩) 0 (by decide +kernel) t
  have H1 := shift_meet (yp ⟨2824812399146407721727,4371823119477393063936⟩) 3
    (xp ⟨28601225541357378182493,44264709084708604772352⟩) 0 (by decide +kernel) t
  have H2 := shift_meet (yp ⟨28601225541357378182493,44264709084708604772352⟩) 10
    (xp ⟨9533741847119126060829,14754903028236201590784⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at H0 H1 H2
  rw [show 10269216608115228529+30359882774148562944*(10+16*t)=313868044349600857969+485758124386377007104*t by omega,
      show 311927454471500066589+922181439264762599424*(10+16*t)=9533741847119126060829+14754903028236201590784*t by omega]
  exact fun hx => H2 (Q (H1 (P (H0 hx))))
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



def Proposed (i : Nat) : Prop := ∃ t, i=a (173+512*(10+16*t))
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
  have e : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*(10+16*t))) = a (173+512*(10+16*t)) := by
    unfold JointGate92V7Last22Guard.edge22 a
    omega
  have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*(10+16*t)))
  rw [e] at live
  exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W173OddRGeneral
