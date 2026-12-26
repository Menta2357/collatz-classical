import ShadowOrientedForwardActive1663
namespace ShadowOrientedForwardDyadicExtension
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock CentralBridge
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem meet1037 (t : Nat) :
    orbit (X (15373+16384*t)) 14=orbit (Y (15373+16384*t)) 14 := by
  let root : Prog := ⟨15373,16384⟩
  let terminal : Prog := ⟨18470,19683⟩
  have E := meet_sound (xp root) 14 terminal 0 (by decide +kernel) t
  have F := meet_sound (yp root) 14 terminal 0 (by decide +kernel) t
  rw [xp_at] at E
  rw [yp_at] at F
  exact E.trans F.symm

theorem meet1663 (t : Nat) :
    orbit (X (99967+262144*t)) 18=orbit (Y (99967+262144*t)) 18 := by
  let root : Prog := ⟨99967,262144⟩
  let terminal : Prog := ⟨202664,531441⟩
  have E := meet_sound (xp root) 18 terminal 0 (by decide +kernel) t
  have F := meet_sound (yp root) 18 terminal 0 (by decide +kernel) t
  rw [xp_at] at E
  rw [yp_at] at F
  exact E.trans F.symm

def Guard (a : Nat) : Prop := a%16384=15373 ∨ a%262144=99967

theorem transfer (a : Nat) (g : Guard a) : Transfer a := by
  rcases g with h|h
  · have eq : a=15373+16384*(a/16384) := by omega
    rw [eq]
    intro hx
    have H := (converges_shift _ 14).mpr hx
    rw [meet1037] at H
    exact (converges_shift _ 14).mp H
  · have eq : a=99967+262144*(a/262144) := by omega
    rw [eq]
    intro hx
    have H := (converges_shift _ 18).mpr hx
    rw [meet1663] at H
    exact (converges_shift _ 18).mp H

theorem disjoint (a : Nat) : ¬(a%16384=15373 ∧ a%262144=99967) := by omega

theorem includes1037 (t : Nat) : Guard (ShadowOrientedForwardFresh1037.a t) := by
  left
  unfold ShadowOrientedForwardFresh1037.a
  omega

theorem includes1663 (t : Nat) : Guard (ShadowOrientedForwardFresh1663.a t) := by
  right
  unfold ShadowOrientedForwardFresh1663.a
  omega

theorem net1037 (t : Nat) : Guard (ShadowOrientedForwardFresh1037.a t) ∧
    LiveNow (ShadowOrientedForwardFresh1037.a t) ∧
    ¬CompressionDelta.Updated (ShadowOrientedForwardFresh1037.a t) :=
  ⟨includes1037 t,ShadowOrientedForwardActive1037V3.fresh t⟩

theorem net1663 (t : Nat) : Guard (ShadowOrientedForwardFresh1663.a t) ∧
    LiveNow (ShadowOrientedForwardFresh1663.a t) ∧
    ¬CompressionDelta.Updated (ShadowOrientedForwardFresh1663.a t) :=
  ⟨includes1663 t,ShadowOrientedForwardActive1663.fresh t⟩

end ShadowOrientedForwardDyadicExtension
