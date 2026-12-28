import Job91OddRest28W23Delta1021
namespace NexoShared14Bank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000

def O : Prog := ⟨10976344567366118397,11673330234144325632⟩
def J : Prog := ⟨742577385341540517,789730223053602816⟩
structure Row where
  r : Nat
  b : Nat
  ky : Nat
  deriving DecidableEq, Repr
def bank : List Row := [⟨14,6,63⟩,
⟨30,7,64⟩,
⟨69,7,64⟩,
⟨28,8,65⟩,
⟨165,8,65⟩,
⟨166,8,65⟩,
⟨254,8,65⟩,
⟨62,9,66⟩,
⟨85,9,66⟩,
⟨220,9,66⟩,
⟨77,10,67⟩,
⟨198,10,67⟩,
⟨92,11,68⟩,
⟨190,11,68⟩,
⟨246,11,68⟩,
⟨31,12,69⟩,
⟨230,12,69⟩,
⟨233,12,69⟩,
⟨26,14,71⟩,
⟨122,14,71⟩,
⟨180,14,71⟩,
⟨174,15,72⟩,
⟨108,16,73⟩,
⟨68,17,74⟩,
⟨13,18,75⟩,
⟨10,19,76⟩,
⟨128,19,76⟩,
⟨239,19,76⟩,
⟨159,20,77⟩,
⟨188,20,77⟩,
⟨240,20,77⟩,
⟨255,20,77⟩,
⟨37,21,78⟩,
⟨41,21,78⟩,
⟨44,21,78⟩,
⟨113,21,78⟩,
⟨27,22,79⟩,
⟨49,22,79⟩,
⟨182,22,79⟩,
⟨205,22,79⟩,
⟨219,22,79⟩,
⟨109,28,85⟩,
⟨105,29,86⟩,
⟨192,29,86⟩,
⟨5,30,87⟩,
⟨187,30,87⟩,
⟨63,31,88⟩,
⟨4,32,89⟩,
⟨9,32,89⟩,
⟨162,32,89⟩,
⟨215,33,90⟩,
⟨221,33,90⟩,
⟨176,34,91⟩,
⟨204,35,92⟩]
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
theorem lift_at (p : Prog) (g : Row) (v : Nat) :
    (lift p g).at v=p.at (g.r+2^g.b*v) := by
  simp only [lift,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
def ok (g : Row) : Bool := meet (yp (lift J g)) (g.ky-34) (yp (lift O g)) g.ky
theorem bankOK : bank.all ok = true := by decide +kernel
theorem checkJ : Q19Exact.checkLeaf J := by decide +kernel
theorem sepJ : Q19Exact.separate J := by decide +kernel
theorem gateJ : AvoidGate J.a J.d := by decide +kernel
theorem priceJ (w : Nat) : NewDown (O.at w) (J.at w) :=
  AutoRank.sound weights522 ⟨O.a,O.d,J.a,J.d⟩ (by decide +kernel) w
theorem paidJ (w : Nat) (get : Get (O.at w)) : Transfer (J.at w) :=
  Q19Exact.payExact checkJ sepJ (priceJ w) ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J 1021)⟩ gateJ get
theorem paid (g : Row) (h : g∈bank) (v : Nat)
    (get : Get ((lift O g).at v)) : Transfer ((lift O g).at v) := by
  have Hx := shift_meet (xp O) 48 (xp J) 14 (by decide +kernel) (g.r+2^g.b*v)
  have Hy := shift_meet (yp (lift J g)) (g.ky-34) (yp (lift O g)) g.ky (List.all_eq_true.mp bankOK g h) v
  rw [xp_at,xp_at] at Hx
  rw [yp_at,yp_at,lift_at,lift_at] at Hy
  rw [lift_at] at get ⊢
  exact fun H => Hy (paidJ _ get (Hx H))
#print axioms bankOK
#print axioms paid
end NexoShared14Bank

