import ExponentDoublePrice
namespace ExponentDoubleSkip
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
theorem bridge (t org : Nat) (budget : 11000*4^8*U.at t≤org) (get : Get org) :
    Converges (3*U.at t-1) → Converges (243*U.at t-1) := by
  have p1 := Q19Exact.payExact (p:=J1) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J1 t org (by decide +kernel) (by decide +kernel) (by decide +kernel) budget)
    ⟨Q19Exact.notPhase t (by decide +kernel), Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
  have p2 := Q19Exact.payExact (p:=K) (w:=t) (by decide +kernel) (by decide +kernel)
    (price K t org (by decide +kernel) (by decide +kernel) (by decide +kernel) budget)
    ⟨Q19Exact.notPhase t (by decide +kernel), Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
  have p3 := Q19Exact.payExact (p:=J) (w:=t) (by decide +kernel) (by decide +kernel)
    (price J t org (by decide +kernel) (by decide +kernel) (by decide +kernel) budget)
    ⟨Q19Exact.notPhase t (by decide +kernel), Q19Exact.notPhase t (by decide +kernel)⟩ (by decide +kernel) get
  have a := shift_meet L 7 (xp J1) 11 (by decide +kernel) t
  have b := shift_meet (yp J1) 52 (xp K) 12 (by decide +kernel) t
  have c := shift_meet (yp K) 63 (xp J) 125 (by decide +kernel) t
  have f := shift_meet (yp J) 26 R 0 (by decide +kernel) t
  rw [xp_at] at a
  rw [yp_at,xp_at] at b c
  rw [yp_at] at f
  have hl : L.at t=3*U.at t-1 := by
    dsimp [L,Prog.at]
    rw [Nat.mul_add,Nat.mul_assoc]
    have pos : 0<U.a := by decide
    omega
  have hr : R.at t=243*U.at t-1 := by
    dsimp [R,Prog.at]
    rw [Nat.mul_add,Nat.mul_assoc]
    have pos : 0<U.a := by decide
    omega
  rw [←hl,←hr]
  exact fun h => f (p3 (c (p2 (b (p1 (a h))))))

#print axioms bridge
end ExponentDoubleSkip
