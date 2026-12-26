import Even594ParametricPort
namespace J22Rest28W173Even854
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
def z (v : Nat) := 103528+262144*v
def A (v : Nat) := 9900199780181297898239388669+25068285795528950566707265536*v
def K (v : Nat) := 112007477482445303670199+283614019828880035069728*v
def AD : Nat := 1604370290913852836269264994304
def KD : Nat := 18151297269048322244462592
def admiss (r : Nat) : Bool :=
  J22Rest28RankedCore.leafCore (A r) AD (K r) KD &&
  @decide (PortV7ExteriorGuard.Avoids (K r) KD) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 (K r) KD) &&
  decide (J22Rest28RankedCore.LateOK (K r) KD)
def Guard (v : Nat) : Prop := admiss (v%64)=true
def Proposed (i : Nat) : Prop := ∃ v, Guard v ∧ i=a (173+512*z v)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

private theorem kpay (v : Nat) (hv : Guard v)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*z v))) :
    Transfer (K v) := by
  let r := v%64
  let q := v/64
  have eq : v=r+64*q := by dsimp [r,q]; omega
  have aa : a (173+512*z v)=A r+AD*q := by rw [eq]; unfold a z A AD; omega
  have kk : K v=K r+KD*q := by rw [eq]; unfold K KD; omega
  have h : admiss r=true := hv
  simp only [admiss, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,he⟩,hf⟩,hl⟩ := h
  rw [aa] at ih
  rw [kk]
  exact J22Rest28RankedCore.pay (A r) AD (K r) KD q ih hc (PortV7ExteriorGuard.notRemoved _ _ _ he) hf hl

private theorem bridge (v : Nat) (hk : Transfer (K v)) :
    J22Rest28W173H1Direct.Bridge (z v) := by
  unfold J22Rest28W173H1Direct.Bridge z
  have hc : Transfer (1194746426479416572482130+3025216211508053707410432*v) := by
    apply Even594ParametricPort.mod_route
    · have eq : 1194746426479416572482130+3025216211508053707410432*v = 594+1024*(1166744557108805246564+2954312706550833698643*v) := by omega
      rw [eq,Nat.add_mul_mod_self_left]
    · rw [show (3*(1194746426479416572482130+3025216211508053707410432*v)-22)/32 = K v by unfold K; omega]
      exact hk
  have H0 := shift_meet (yp ⟨3143108213058660539694961,7958661109946400884391936⟩) 22 (xp ⟨1194746426479416572482130,3025216211508053707410432⟩) 0 (by decide +kernel) v
  rw [yp_at,xp_at] at H0
  have H3 := shift_meet (yp ⟨1194746426479416572482130,3025216211508053707410432⟩) 0 (xp ⟨95471911971656813893234461,241744331214621926863405056⟩) 19 (by decide +kernel) v
  rw [yp_at,xp_at] at H3
  rw [show 10269216608115228529+30359882774148562944*(103528+262144*v)=3143108213058660539694961+7958661109946400884391936*v by omega,
      show 311927454471500066589+922181439264762599424*(103528+262144*v)=95471911971656813893234461+241744331214621926863405056*v by omega]
  exact fun hx => H3 (hc (H0 hx))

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


theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨v,hv,rfl⟩ _ _ ih
  exact historical (z v) (bridge v (kpay v hv ih)) ih

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨v,hv,rfl⟩
    have e : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*z v)) = a (173+512*z v) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*z v))
    rw [e] at live
    exact ⟨live.1,live.2,.inr ⟨v,hv,rfl⟩⟩
end J22Rest28W173Even854
