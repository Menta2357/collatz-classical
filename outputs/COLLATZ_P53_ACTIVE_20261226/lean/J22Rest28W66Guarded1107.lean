import J22Rest28W66Partial
namespace J22Rest28W66Guarded1107
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
theorem pay (t : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (8736266054889177228385404152829+12834962327310822690154119954432*t)) :
    Transfer (1755158233908890143549834323+2578606199622633886542987264*t) := by
  have T1 := J22Rest28RankedCore.pay 8736266054889177228385404152829 12834962327310822690154119954432 277671517473867385991282377 407943558924674501581996032 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 8736266054889177228385404152829 12834962327310822690154119954432 87857003575715852598804187 129075891691010291516178432 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 8736266054889177228385404152829 12834962327310822690154119954432 482068606725464211790419 708235345355337676357632 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 8736266054889177228385404152829 12834962327310822690154119954432 13015852381587533718341361 19122354324594117261656064 t ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨1755158233908890143549834323,2578606199622633886542987264⟩) 22 (xp ⟨277671517473867385991282377,407943558924674501581996032⟩) 13 (by decide +kernel) t
  rw [xp_at,xp_at] at H0
  have H1 := shift_meet (yp ⟨277671517473867385991282377,407943558924674501581996032⟩) 25 (xp ⟨87857003575715852598804187,129075891691010291516178432⟩) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at H1
  have H2 := shift_meet (yp ⟨87857003575715852598804187,129075891691010291516178432⟩) 17 (xp ⟨482068606725464211790419,708235345355337676357632⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨482068606725464211790419,708235345355337676357632⟩) 10 (xp ⟨13015852381587533718341361,19122354324594117261656064⟩) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨13015852381587533718341361,19122354324594117261656064⟩) 0 (yp ⟨1755158233908890143549834323,2578606199622633886542987264⟩) 15 (by decide +kernel) t
  rw [yp_at,yp_at] at H4

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (H1 (T1 (H0 hx))))))))

theorem payFrom (z : Nat) (hz : z%134217728=91356854)
    (ih : RankedUnion.Lower Joint1001.Candidate (J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*z)) :
    Transfer (J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*z) := by
  have eq : z=91356854+134217728*(z/134217728) := by omega
  rw [show J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*z=8736266054889177228385404152829+12834962327310822690154119954432*(z/134217728) by
    calc
      _ = J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*(91356854+134217728*(z/134217728)) := congrArg (fun x => J22Rest28W66Guard.a0+J22Rest28W66Guard.ad*x) eq
      _ = _ := by unfold J22Rest28W66Guard.a0 J22Rest28W66Guard.ad; omega] at ih
  rw [show J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*z=1755158233908890143549834323+2578606199622633886542987264*(z/134217728) by
    calc
      _ = J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*(91356854+134217728*(z/134217728)) := congrArg (fun x => J22Rest28W66Guard.c0+J22Rest28W66Guard.cd*x) eq
      _ = _ := by unfold J22Rest28W66Guard.c0 J22Rest28W66Guard.cd; omega]
  exact pay _ ih
end J22Rest28W66Guarded1107
