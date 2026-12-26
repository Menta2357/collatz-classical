import ShadowOrientedGetReverseOne
namespace ShadowOrientedGetAdmissionWallV2
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance CentralBridge VecinosResiduals
open ShadowOrientedRegionCheapRRows (target0)
open ShadowOrientedGetReverseOne (m0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem liveNecessary {i : Nat} (h : LiveNow i) :
    i%2=1 ∧ i%3≠2 ∧ i%32≠15 := by
  have H : P53Local521.Live i := h.1.1.1.1
  have N := (P53Local521.liveSpec i).mp H
  have P : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := N.1.1.1.1
  refine ⟨P.1,?_,P.2.2.1⟩
  intro r
  exact P.2.1.1 (by omega)

theorem veto0 (t : Nat) : ¬LiveNow (m0.at t) := by
  intro h
  have H := (liveNecessary h).2.1
  change (491906236301+521838526464*t)%3≠2 at H
  omega

theorem veto1 (t : Nat) : ¬LiveNow (2951437417810+3131031158784*t) := by
  intro h; have H := (liveNecessary h).1; omega

theorem veto2 (t : Nat) : ¬LiveNow (11805749671242+12524124635136*t) := by
  intro h; have H := (liveNecessary h).1; omega

theorem veto3 (t : Nat) : ¬LiveNow (1475718708905+1565515579392*t) := by
  intro h; have H := (liveNecessary h).2.1; omega

theorem veto4 (t : Nat) : ¬LiveNow (target0.at t) := by
  intro h
  have H := (liveNecessary h).2.2
  change (437249987823+463856467968*t)%32≠15 at H
  omega

private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem reduceTo15 (t : Nat) : Transfer (m0.at t) ↔ Transfer (target0.at t) := by
  have L := eqConv (xp m0) (xp target0) 3 6 (by decide +kernel) t
  have R := eqConv (yp m0) (yp target0) 0 3 (by decide +kernel) t
  rw [xp_at,xp_at] at L
  rw [yp_at,yp_at] at R
  constructor
  · intro hm hx; exact R.mp (hm (L.mpr hx))
  · intro hp hx; exact R.mpr (hp (L.mp hx))

theorem reverseIff15 (t : Nat) :
    (Converges (Y (ShadowOrientedGetAdapterFirst.j0.at t)) →
      Converges (X (ShadowOrientedGetAdapterFirst.j0.at t))) ↔ Transfer (target0.at t) :=
  (ShadowOrientedGetReverseOne.reverseIffTransfer t).trans (reduceTo15 t)
end ShadowOrientedGetAdmissionWallV2
