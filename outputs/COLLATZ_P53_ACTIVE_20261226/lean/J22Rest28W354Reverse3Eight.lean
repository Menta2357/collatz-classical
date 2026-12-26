import J22Rest28W354Reverse3
namespace J22Rest28W354Reverse3Eight
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
def m (t : Nat) := 63273560260685343072971+79766443076872509863361*t
def leaf (t : Nat) := 316010977384870800459549+398382381762377442951168*t
theorem pay (t h u : Nat) (hu : 0<u) (hm : m t+1=2^h*u) (exit : (3^h*u)%4=3) :
    Transfer (leaf t) := by
  have Hx := meet_sound (xp ⟨316010977384870800459549,398382381762377442951168⟩) 15
    ⟨189820680782056029218915,239299329230617529590083⟩ 0 (by decide +kernel) t
  have Hy := meet_sound (yp ⟨316010977384870800459549,398382381762377442951168⟩) 15
    ⟨63273560260685343072971,79766443076872509863361⟩ 0 (by decide +kernel) t
  rw [xp_at] at Hx
  rw [yp_at] at Hy
  change orbit (X (leaf t)) 15=189820680782056029218915+239299329230617529590083*t at Hx
  change orbit (Y (leaf t)) 15=m t at Hy
  have hx : orbit (X (leaf t)) 15=3*m t+2 := by rw [Hx]; unfold m; omega
  have ht : m t=2^h*u-1 := by omega
  have eq := J22Rest28W354Reverse3.adaptive h u hu exit
  rw [←ht] at eq
  intro conv
  have cv := (converges_shift (X (leaf t)) 15).mpr conv
  rw [hx] at cv
  have cv2 := (converges_shift (3*m t+2) (h+2)).mpr cv
  rw [eq] at cv2
  have cv3 := (converges_shift (m t) (h+2)).mp cv2
  rw [←Hy] at cv3
  exact (converges_shift (Y (leaf t)) 15).mp cv3
end J22Rest28W354Reverse3Eight
