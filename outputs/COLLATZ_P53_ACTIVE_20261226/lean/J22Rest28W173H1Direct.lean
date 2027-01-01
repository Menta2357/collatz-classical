import J22Rest28RankedUnion
namespace J22Rest28W173H1Direct
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def Bridge (z : Nat) : Prop :=
  Converges (Y (10269216608115228529+30359882774148562944*z)) → Converges (X (311927454471500066589+922181439264762599424*z))

private theorem bridge0 (t : Nat) : Bridge (232+256*t) := by
  unfold Bridge
  have H := shift_meet (yp ⟨7053762020210581831537,7772129990182032113664⟩) 22 (xp ⟨214258021363896423132957,236078448451779225452544⟩) 19 (by decide +kernel) t
  rw [yp_at,xp_at] at H
  rw [show 10269216608115228529+30359882774148562944*(232+256*t)=7053762020210581831537+7772129990182032113664*t by omega,
      show 311927454471500066589+922181439264762599424*(232+256*t)=214258021363896423132957+236078448451779225452544*t by omega]
  exact H

private theorem bridge1 (t : Nat) : Bridge (168+512*t) := by
  unfold Bridge
  have H := shift_meet (yp ⟨5110729522665073803121,15544259980364064227328⟩) 23 (xp ⟨155238409250951616769821,472156896903558450905088⟩) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at H
  rw [show 10269216608115228529+30359882774148562944*(168+512*t)=5110729522665073803121+15544259980364064227328*t by omega,
      show 311927454471500066589+922181439264762599424*(168+512*t)=155238409250951616769821+472156896903558450905088*t by omega]
  exact H

private theorem bridge2 (t : Nat) : Bridge (80+1024*t) := by
  unfold Bridge
  have H := shift_meet (yp ⟨2439059838540000264049,31088519960728128454656⟩) 24 (xp ⟨74086442595652508020509,944313793807116901810176⟩) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at H
  rw [show 10269216608115228529+30359882774148562944*(80+1024*t)=2439059838540000264049+31088519960728128454656*t by omega,
      show 311927454471500066589+922181439264762599424*(80+1024*t)=74086442595652508020509+944313793807116901810176*t by omega]
  exact H

private theorem bridge3 (t : Nat) : Bridge (296+1024*t) := by
  unfold Bridge
  have H := shift_meet (yp ⟨8996794517756089859953,31088519960728128454656⟩) 24 (xp ⟨273277633476841229496093,944313793807116901810176⟩) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at H
  rw [show 10269216608115228529+30359882774148562944*(296+1024*t)=8996794517756089859953+31088519960728128454656*t by omega,
      show 311927454471500066589+922181439264762599424*(296+1024*t)=273277633476841229496093+944313793807116901810176*t by omega]
  exact H

private theorem bridge4 (t : Nat) : Bridge (520+1024*t) := by
  unfold Bridge
  have H := shift_meet (yp ⟨15797408259165367959409,31088519960728128454656⟩) 24 (xp ⟨479846275872148051767069,944313793807116901810176⟩) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at H
  rw [show 10269216608115228529+30359882774148562944*(520+1024*t)=15797408259165367959409+31088519960728128454656*t by omega,
      show 311927454471500066589+922181439264762599424*(520+1024*t)=479846275872148051767069+944313793807116901810176*t by omega]
  exact H

def Domain (z : Nat) : Prop :=
  ∃ t, z=232+256*t ∨ z=168+512*t ∨ z=80+1024*t ∨ z=296+1024*t ∨ z=520+1024*t
def Proposed (i : Nat) : Prop := ∃ z, Domain z ∧ i=a (173+512*z)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

private theorem middle (z : Nat) (hz : Domain z) : Bridge z := by
  obtain ⟨t,h|h|h|h|h⟩ := hz
  · rw [h]; exact bridge0 t
  · rw [h]; exact bridge1 t
  · rw [h]; exact bridge2 t
  · rw [h]; exact bridge3 t
  · rw [h]; exact bridge4 t

theorem solve (z : Nat) (hz : Domain z)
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

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (middle z hz (T1 (H0 hx))))))))

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨z,hz,rfl⟩ _ _ ih
  exact solve z hz ih

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨z,hz,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*z)) = a (173+512*z) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*z))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨z,hz,rfl⟩⟩
end J22Rest28W173H1Direct
