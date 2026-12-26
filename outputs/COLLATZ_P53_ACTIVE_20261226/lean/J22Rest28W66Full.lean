import J22Rest28W66Net15
namespace J22Rest28W66Full
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Proposed (i : Nat) : Prop := ∃ t, i=a (66+512*t)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solve (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (66+512*t))) :
    Transfer (a (66+512*t)) := by
  rw [show a (66+512*t)=12361359732292062637053+95627921278110315577344*t by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (66+512*t)=163519811728605205+1264995115589523456*t by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 15697901925946099825 121439531096594251776 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 70640558666757449215 546477889934674132992 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 1271530056001634085883 9836602018824134393856 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 2009331446521100777683 15544259980364064227328 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T5 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 238411885500306391101 1844362878529525198848 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T6 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 94187411555676598951 728637186579565510656 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T7 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 11773426444459574865 91079648322445688832 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T8 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 105960838000136173791 819716834902011199488 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T9 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 5886713222229787431 45539824161222844416 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T10 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 70640558666757449181 546477889934674132992 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T11 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 13245104750017021717 102464604362751399936 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T12 : Transfer (2483457140628191571+19212113318015887488*t) := by
    by_cases h : t%17179869184=12652269872
    · exact J22Rest28W66Net15.payFrom t h ih
    · exact J22Rest28W66Retained.pay339 t h ih
  have T13 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 1962237740743262473 15179941387074281472 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T14 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 119205942750153195285 922181439264762599424 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T15 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 44702228531307448231 345818039724285974784 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T16 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 357617828250459585853 2766544317794287798272 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T17 := J22Rest28RankedCore.pay 12361359732292062637053 95627921278110315577344 125583215407568798323 971516248772754014208 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨163519811728605205,1264995115589523456⟩) 9 (xp ⟨15697901925946099825,121439531096594251776⟩) 14 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨15697901925946099825,121439531096594251776⟩) 12 (xp ⟨70640558666757449215,546477889934674132992⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨70640558666757449215,546477889934674132992⟩) 3 (xp ⟨1271530056001634085883,9836602018824134393856⟩) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨1271530056001634085883,9836602018824134393856⟩) 10 (xp ⟨2009331446521100777683,15544259980364064227328⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨2009331446521100777683,15544259980364064227328⟩) 23 (xp ⟨238411885500306391101,1844362878529525198848⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H4
  have H5 := shift_meet (yp ⟨238411885500306391101,1844362878529525198848⟩) 12 (xp ⟨94187411555676598951,728637186579565510656⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H5
  have H6 := shift_meet (yp ⟨94187411555676598951,728637186579565510656⟩) 13 (xp ⟨11773426444459574865,91079648322445688832⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at H6
  have H7 := shift_meet (yp ⟨11773426444459574865,91079648322445688832⟩) 0 (xp ⟨105960838000136173791,819716834902011199488⟩) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at H7
  have H8 := shift_meet (yp ⟨105960838000136173791,819716834902011199488⟩) 13 (xp ⟨5886713222229787431,45539824161222844416⟩) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at H8
  have H9 := shift_meet (yp ⟨5886713222229787431,45539824161222844416⟩) 7 (xp ⟨70640558666757449181,546477889934674132992⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at H9
  have H10 := shift_meet (yp ⟨70640558666757449181,546477889934674132992⟩) 15 (xp ⟨13245104750017021717,102464604362751399936⟩) 11 (by decide +kernel) t
  rw [yp_at,xp_at] at H10
  have H11 := shift_meet (yp ⟨13245104750017021717,102464604362751399936⟩) 11 (xp ⟨2483457140628191571,19212113318015887488⟩) 7 (by decide +kernel) t
  rw [yp_at,xp_at] at H11
  have H12 := shift_meet (yp ⟨2483457140628191571,19212113318015887488⟩) 7 (xp ⟨1962237740743262473,15179941387074281472⟩) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at H12
  have H13 := shift_meet (yp ⟨1962237740743262473,15179941387074281472⟩) 11 (xp ⟨119205942750153195285,922181439264762599424⟩) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at H13
  have H14 := shift_meet (yp ⟨119205942750153195285,922181439264762599424⟩) 11 (xp ⟨44702228531307448231,345818039724285974784⟩) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at H14
  have H15 := shift_meet (yp ⟨44702228531307448231,345818039724285974784⟩) 0 (xp ⟨357617828250459585853,2766544317794287798272⟩) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at H15
  have H16 := shift_meet (yp ⟨357617828250459585853,2766544317794287798272⟩) 11 (xp ⟨125583215407568798323,971516248772754014208⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H16
  have H17 := shift_meet (yp ⟨125583215407568798323,971516248772754014208⟩) 19 (yp ⟨163519811728605205,1264995115589523456⟩) 11 (by decide +kernel) t
  rw [yp_at,yp_at] at H17

  exact fun hx => H17 (T17 (H16 (T16 (H15 (T15 (H14 (T14 (H13 (T13 (H12 (T12 (H11 (T11 (H10 (T10 (H9 (T9 (H8 (T8 (H7 (T7 (H6 (T6 (H5 (T5 (H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))))))))))))))))))))))))))))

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
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(66+512*t)) = a (66+512*t) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(66+512*t))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨t,rfl⟩⟩
end J22Rest28W66Full
