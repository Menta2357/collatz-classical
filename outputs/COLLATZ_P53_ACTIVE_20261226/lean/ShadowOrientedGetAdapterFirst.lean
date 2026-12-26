import ShadowOrientedR9WholeBarrier
namespace ShadowOrientedGetAdapterFirst
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance CentralBridge
open ShadowOrientedRegionCheapRRows (root0 target0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def j0 : Prog := ⟨2331999935059,2473901162496⟩
private theorem eqConv (p q : Prog) (k l : Nat) (ok : meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l ok t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem leftBook (t : Nat) : Converges (X (root0.at t)) ↔ Converges (X (j0.at t)) := by
  rw [←xp_at,←xp_at]
  calc
    _ ↔ Converges ((⟨25214037627940,26748301344768⟩ : Prog).at t) := eqConv (xp root0) _ 0 5 (by decide +kernel) t
    _ ↔ Converges ((⟨14941651927667,15850845241344⟩ : Prog).at t) := eqConv _ _ 1 5 (by decide +kernel) t
    _ ↔ Converges ((⟨14941651927666,15850845241344⟩ : Prog).at t) := eqConv _ _ 4 4 (by decide +kernel) t
    _ ↔ Converges ((⟨13281468380147,14089640214528⟩ : Prog).at t) := eqConv _ _ 0 3 (by decide +kernel) t
    _ ↔ Converges ((⟨8854312253431,9393093476352⟩ : Prog).at t) := eqConv _ _ 0 1 (by decide +kernel) t
    _ ↔ Converges ((⟨7870499780827,8349416423424⟩ : Prog).at t) := eqConv _ _ 0 3 (by decide +kernel) t
    _ ↔ Converges ((⟨6995999805179,7421703487488⟩ : Prog).at t) := eqConv _ _ 0 3 (by decide +kernel) t
    _ ↔ Converges ((⟨4663999870119,4947802324992⟩ : Prog).at t) := eqConv _ _ 0 1 (by decide +kernel) t
    _ ↔ Converges ((xp j0).at t) := eqConv _ _ 1 0 (by decide +kernel) t

theorem rightBook (t : Nat) : Converges (Y (j0.at t)) ↔ Converges (target0.at t) := by
  rw [←yp_at]
  calc
    _ ↔ Converges ((⟨1475718708905,1565515579392⟩ : Prog).at t) := eqConv (yp j0) _ 7 0 (by decide +kernel) t
    _ ↔ _ := eqConv _ target0 0 3 (by decide +kernel) t

theorem historicalPrice (t : Nat) : NewDown (root0.at t) (j0.at t) := by
  exact AutoRank.sound weights522 ⟨root0.a,root0.d,j0.a,j0.d⟩ (by decide +kernel) t

theorem fromGet (t : Nat) (get : Rest28Triple.Get (root0.at t))
    (live : LiveNow (j0.at t)) (outside : ¬Rest28Triple.Candidate (j0.at t)) :
    Converges (X (root0.at t)) → Converges (target0.at t) := by
  intro hx
  exact (rightBook t).mp (get _ live outside (historicalPrice t) ((leftBook t).mp hx))

theorem reverseNeeded (t : Nat) :
    (Converges (target0.at t) → Converges (X (root0.at t))) ↔
      (Converges (Y (j0.at t)) → Converges (X (j0.at t))) := by
  constructor
  · intro h y
    exact (leftBook t).mp (h ((rightBook t).mp y))
  · intro h y
    exact (leftBook t).mpr (h ((rightBook t).mpr y))
end ShadowOrientedGetAdapterFirst
