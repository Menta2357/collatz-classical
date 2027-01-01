import Job92Shared14BankDelta1021
namespace NexoShared29Bank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000

def O : Prog := ⟨10976344567366118397,11673330234144325632⟩
def J : Prog := ⟨293363905320114771,311992186885373952⟩
structure Row where
  r : Nat
  b : Nat
  kx : Nat
  deriving DecidableEq, Repr
def bank : List Row := [⟨15,5,62⟩,
⟨37,6,63⟩,
⟨55,6,63⟩,
⟨53,7,64⟩,
⟨88,7,64⟩,
⟨103,7,64⟩,
⟨7,8,65⟩,
⟨21,8,65⟩,
⟨248,8,65⟩,
⟨253,8,65⟩,
⟨11,10,67⟩,
⟨29,10,67⟩,
⟨61,10,67⟩,
⟨71,10,67⟩,
⟨252,10,67⟩,
⟨8,11,68⟩,
⟨84,12,69⟩,
⟨105,12,69⟩,
⟨176,13,70⟩,
⟨20,14,71⟩,
⟨48,14,71⟩,
⟨81,14,71⟩,
⟨125,15,72⟩,
⟨221,15,72⟩,
⟨224,18,75⟩,
⟨17,19,76⟩,
⟨32,20,77⟩,
⟨52,20,77⟩,
⟨126,22,79⟩,
⟨129,22,79⟩,
⟨161,22,79⟩,
⟨107,23,80⟩,
⟨6,24,81⟩,
⟨95,28,85⟩,
⟨173,30,87⟩,
⟨236,30,87⟩]
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
theorem lift_at (p : Prog) (g : Row) (v : Nat) :
    (lift p g).at v=p.at (g.r+2^g.b*v) := by
  simp only [lift,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
def ok (g : Row) : Bool := meet (xp (lift O g)) g.kx (xp (lift J g)) (g.kx-29)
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
  have Hx := shift_meet (xp (lift O g)) g.kx (xp (lift J g)) (g.kx-29) (List.all_eq_true.mp bankOK g h) v
  have Hy := shift_meet (yp J) 7 (yp O) 36 (by decide +kernel) (g.r+2^g.b*v)
  rw [xp_at,xp_at,lift_at,lift_at] at Hx
  rw [yp_at,yp_at] at Hy
  rw [lift_at] at get ⊢
  exact fun H => Hy (paidJ _ get (Hx H))
#print axioms bankOK
#print axioms paid
end NexoShared29Bank

