import NexoR370ProjectedSevenLocal
namespace NexoOddTernaryInverseRouter
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
structure Route where
  a : Nat
  b : Nat
  q : Nat
  m : Nat
  c : Nat
  y : Nat
def O (p : Route) : Prog := ⟨p.a,2^p.b*3^(p.q+3)⟩
def K (p : Route) : Prog := ⟨(2^p.m*p.a-p.c)/3^p.q,2^p.m*(O p).d/3^p.q⟩
def Grammar (p : Route) : Prop :=
  0<p.a ∧ p.a<(O p).d ∧ p.a%2=1 ∧ 4≤p.b ∧ p.b≤16 ∧
  1≤p.q ∧ p.q≤5 ∧ 1≤p.m ∧ p.m≤5 ∧ 2^p.m<3^p.q ∧
  0<p.c ∧ p.c≤265 ∧ p.c%2=1 ∧ p.c<2^p.m*p.a ∧
  (2^p.m*p.a-p.c)%3^p.q=0 ∧ p.y≤16
instance (p : Route) : Decidable (Grammar p) := by unfold Grammar; infer_instance
def Good (p : Route) : Prop :=
  Grammar p ∧ NexoR370ProjectedSevenLocal.LeafOK (O p) (K p) ∧
  meet (xp (O p)) 4 (xp (K p)) (4+p.m)=true ∧
  meet (yp (K p)) (p.y+p.m) (yp (O p)) p.y=true
instance (p : Route) : Decidable (Good p) := by unfold Good; infer_instance
theorem pay (p : Route) (v : Nat) (ok : Good p)
    (get : ∀ j, LiveNow j → ¬Rest28Triple.Candidate j → newRank j < newRank ((O p).at v) → Transfer j) : Transfer ((O p).at v) := by
  obtain ⟨_,leaf,hx,hy⟩ := ok
  have P := NexoR370ProjectedSevenLocal.leaf (O p) (K p) v leaf get
  have Hx := shift_meet (xp (O p)) 4 (xp (K p)) (4+p.m) hx v
  have Hy := shift_meet (yp (K p)) (p.y+p.m) (yp (O p)) p.y hy v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at] at Hy
  exact fun H => Hy (P (Hx H))
def first : Route := ⟨4155,10,2,3,3,10⟩
def second : Route := ⟨6477,10,2,3,3,10⟩
def third : Route := ⟨17727,10,2,3,3,10⟩
theorem firstGood : Good first := by decide +kernel
theorem secondGood : Good second := by decide +kernel
theorem thirdGood : Good third := by decide +kernel
#print axioms pay
#print axioms firstGood
#print axioms secondGood
#print axioms thirdGood
end NexoOddTernaryInverseRouter
