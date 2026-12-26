import ShadowOrientedGetAdapterFirst
namespace ShadowOrientedGetReverseOne
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance CentralBridge
open ShadowOrientedRegionCheapRRows (root0 target0)
open ShadowOrientedGetAdapterFirst (j0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def m0 : Prog := ⟨491906236301,521838526464⟩
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem leftBook (t : Nat) : Converges (Y (j0.at t)) ↔ Converges (X (m0.at t)) := by
  rw [←yp_at,←xp_at]
  exact eqConv (yp j0) (xp m0) 7 0 (by decide +kernel) t

theorem rightBook (t : Nat) : Converges (Y (m0.at t)) ↔ Converges (X (j0.at t)) := by
  rw [←yp_at,←xp_at]
  exact eqConv (yp m0) (xp j0) 0 7 (by decide +kernel) t

theorem sourcePrice (t : Nat) : NewDown (root0.at t) (m0.at t) := by
  exact AutoRank.sound weights522 ⟨root0.a,root0.d,m0.a,m0.d⟩ (by decide +kernel) t

theorem reverseFromTransfer (t : Nat) (pay : Transfer (m0.at t)) :
    Converges (Y (j0.at t)) → Converges (X (j0.at t)) :=
  fun h => (rightBook t).mp (pay ((leftBook t).mp h))

theorem reverseFromGet (t : Nat) (get : Rest28Triple.Get (root0.at t))
    (live : LiveNow (m0.at t)) (outside : ¬Rest28Triple.Candidate (m0.at t)) :
    Converges (target0.at t) → Converges (X (root0.at t)) :=
  (ShadowOrientedGetAdapterFirst.reverseNeeded t).mpr
    (reverseFromTransfer t (get _ live outside (sourcePrice t)))

theorem reverseIffTransfer (t : Nat) :
    (Converges (Y (j0.at t)) → Converges (X (j0.at t))) ↔ Transfer (m0.at t) := by
  constructor
  · intro reverse hx
    exact (rightBook t).mpr (reverse ((leftBook t).mpr hx))
  · exact reverseFromTransfer t
end ShadowOrientedGetReverseOne
