import C3Normalize
import Q19Last
namespace C3EvenBridge
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open Rest28Triple (Get)
open Q19Second (org x z j target)
open Q19All (K low twice pay)
open Q19Point (GoodPoint)
open C3Terminal (End)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
private theorem atTwo (p : Prog) (v : Nat) : (twice p).at v=p.at (2*v) := by
  dsimp [twice,Prog.at];rw [Nat.mul_assoc]

theorem linkX (w : Nat) : Converges (x.at (2*w)) → Converges ((yp j).at (2*w)) := by
  have p := shift_meet x 0 (yp j) 10 (by decide +kernel) (2*w)
  exact p

theorem linkK (w : Nat) : Converges ((yp j).at (2*w)) → Converges (3*K.at (2*w)+2) := by
  have f := shift_meet (twice (yp j)) 8 (xp (twice K)) 0 (by decide +kernel) w
  rw [xp_at,atTwo,atTwo] at f
  exact f

theorem linkLow (w : Nat) : Converges (27*K.at (2*w)+20) → Converges (low.at w) := by
  have l := shift_meet (yp (twice K)) 5 low 0 (by decide +kernel) w
  rw [yp_at,atTwo] at l
  exact l

theorem linkTarget (w : Nat) : Converges (27*low.at w+26) → Converges (target.at (2*w)) := by
  have r := shift_meet ⟨27*low.a+26,27*low.d⟩ 0 (twice target) 3 (by decide +kernel) w
  rw [atTwo,show (Prog.mk (27*low.a+26) (27*low.d)).at w=27*low.at w+26 by dsimp [Prog.at,low];omega] at r
  exact r

theorem transferEven (w n d : Nat) (eq : low.at w+1=2^n*d) (e : End (3^n*d))
    (ok : GoodPoint (K.at (2*w))) (get : Get (org (2*w))) : Transfer (org (2*w)) := by
  have p := pay (2*w) ok get
  have core := C3Normalize.normalize _ _ _ eq e
  apply Q19Last.transfer_of_bridge _ get
  intro h
  exact linkTarget w (core (linkLow w (p (linkK w (linkX w h)))))
end C3EvenBridge
