import NexoTernaryMidHeightAdmission
namespace NexoTernaryMidHeightRouter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Route where
  r : Nat
  u : Nat
  a : Nat
  b : Nat
  y : Nat
def O (p : Route) : Prog := ⟨(3^(p.r+1)*(p.u+216*p.a)-3)/4,54*3^(p.r+1)*2^p.b⟩
def K (p : Route) : Prog := ⟨2^p.r*(p.u+216*p.a)-1,216*2^p.r*2^p.b⟩
def Good (p : Route) : Prop :=
  7≤p.r ∧ p.r≤12 ∧ 0<p.u ∧ p.u<216 ∧ p.u%2=1 ∧ p.u%3≠0 ∧ (3^(p.r+1)*p.u-3)%8=4 ∧
  (2^p.r*p.u-1)%54≠9 ∧ p.b≤18 ∧ p.a<2^p.b ∧ p.y≤18 ∧
  NexoR370ProjectedSevenLocal.LeafOK (O p) (K p) ∧
  meet (xp (O p)) 0 (xp (K p)) (p.r+2)=true ∧
  meet (yp (K p)) (p.y+p.r+2) (yp (O p)) p.y=true
instance (p : Route) : Decidable (Good p) := by unfold Good; infer_instance
theorem pay (p : Route) (v : Nat) (ok : Good p)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank ((O p).at v) → Transfer j) : Transfer ((O p).at v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,leaf,hx,hy⟩ := ok
  have P := NexoR370ProjectedSevenLocal.leaf (O p) (K p) v leaf get
  have Hx := shift_meet (xp (O p)) 0 (xp (K p)) (p.r+2) hx v
  have Hy := shift_meet (yp (K p)) (p.y+p.r+2) (yp (O p)) p.y hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (P (Hx H))
def first : Route := ⟨7,7,139,11,12⟩
theorem firstGood : Good first := by decide +kernel
#print axioms pay
#print axioms firstGood
end NexoTernaryMidHeightRouter
