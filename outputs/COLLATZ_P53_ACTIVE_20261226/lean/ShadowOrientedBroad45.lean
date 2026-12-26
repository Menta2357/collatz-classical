import ShadowOrientedBroad15
namespace ShadowOrientedBroad45
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance ShadowOrientedMinimum
set_option maxHeartbeats 1500000
def root : Prog := ⟨45,128⟩
def first : Prog := ⟨25,72⟩
def second : Prog := ⟨9,27⟩

private theorem eqConv {p q : Prog} {k : Nat} (h : Phase85Unweighted.meet p k q 0=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q 0 h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm

theorem exclude (t : Nat) : ¬Minimal (root.at t) false := by
  intro h
  have H : Converges (X (root.at t)) ∧ ¬Converges (Y (root.at t)) := h.1
  have a := eqConv (p:=yp root) (q:=yp first) (k:=4) (by decide +kernel) t
  have b := eqConv (p:=xp first) (q:=xp second) (k:=3) (by decide +kernel) t
  have c := eqConv (p:=xp root) (q:=yp second) (k:=7) (by decide +kernel) t
  rw [yp_at,yp_at] at a
  rw [xp_at,xp_at] at b
  rw [xp_at,yp_at] at c
  have l1 : Y (first.at t)<value (root.at t) false := by
    change 27*(25+72*t)+20<27*(45+128*t)+20
    omega
  have l2 : X (second.at t)<value (root.at t) false := by
    change 3*(9+27*t)+2<27*(45+128*t)+20
    omega
  have good := payReverse h l2 (c.mp H.1)
  have bad : ¬Converges (Y (first.at t)) := fun z => H.2 (a.mpr z)
  exact bad (payForward h l1 (b.mpr good))
end ShadowOrientedBroad45
