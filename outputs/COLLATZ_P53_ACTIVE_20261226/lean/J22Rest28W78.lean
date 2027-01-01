import J22Rest28RankedUnion
namespace J22Rest28W78
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Proposed (i : Nat) : Prop := ∃ t, i=a (78+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (78+512*t))) :
    Transfer (a (78+512*t)) := by
  rw [show a (78+512*t)=14602639137247773158397+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (78+512*t)=193168134750234661+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 98902084992120146905 647677499181836009472 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 1689834842795052822523 11066177271177151193088 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 9272070468011263771 60719765548297125888 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 62586475659076030459 409858417451005599744 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 4636035234005631883 30359882774148562944 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T6 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 37088281872045055069 242879062193188503552 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 14602639137247773158397 95627921278110315577344 13908105702016895649 91079648322445688832 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨193168134750234661,1264995115589523456⟩) 3 (xp ⟨98902084992120146905,647677499181836009472⟩) 12 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨98902084992120146905,647677499181836009472⟩) 11 (xp ⟨1689834842795052822523,11066177271177151193088⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨1689834842795052822523,11066177271177151193088⟩) 10 (xp ⟨9272070468011263771,60719765548297125888⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨9272070468011263771,60719765548297125888⟩) 6 (xp ⟨62586475659076030459,409858417451005599744⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨62586475659076030459,409858417451005599744⟩) 10 (xp ⟨4636035234005631883,30359882774148562944⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨4636035234005631883,30359882774148562944⟩) 0 (xp ⟨37088281872045055069,242879062193188503552⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨37088281872045055069,242879062193188503552⟩) 11 (xp ⟨13908105702016895649,91079648322445688832⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨13908105702016895649,91079648322445688832⟩) 13 (yp ⟨193168134750234661,1264995115589523456⟩) 10 (by decide +kernel) t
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
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(78+512*t)) = a (78+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(78+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W78
