import Job93Shared29BankDelta1021
namespace NexoPaletteChainBank
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open Rest28Triple (Get)
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 2000
def O : Prog := NexoShared29Bank.O
def J0 : Prog := NexoShared29Bank.J
def J1 : Prog := ⟨19579677152560149,20822964865671168⟩
def J3 : Prog := ⟨132162820779781029,140555012843280384⟩
structure Row where
  r : Nat
  b : Nat
  src : Nat
  k : Nat
  l : Nat
  deriving DecidableEq, Repr
def bank : List Row := [⟨0,3,0,16,31⟩,
⟨2,4,1,15,32⟩,
⟨6,4,0,17,32⟩,
⟨10,5,0,18,33⟩,
⟨1,5,0,18,33⟩,
⟨41,6,0,19,34⟩,
⟨89,7,0,20,35⟩,
⟨77,7,0,20,35⟩,
⟨121,8,0,21,36⟩,
⟨173,8,0,21,36⟩]
def lift (p : Prog) (g : Row) : Prog := ⟨p.at g.r,p.d*2^g.b⟩
theorem lift_at (p : Prog) (g : Row) (v : Nat) :
    (lift p g).at v=p.at (g.r+2^g.b*v) := by
  simp only [lift,Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
def j (g : Row) : Prog := if g.src=0 then J1 else J3
def ok (g : Row) : Bool := meet (yp (lift (j g) g)) g.k (xp (lift J0 g)) g.l
theorem bankOK : bank.all ok = true := by decide +kernel
theorem pay1 (w : Nat) (get : Get (O.at w)) : Transfer (J1.at w) :=
  Q19Exact.payExact (by decide +kernel : Q19Exact.checkLeaf J1) (by decide +kernel : Q19Exact.separate J1)
    (AutoRank.sound weights522 ⟨O.a,O.d,J1.a,J1.d⟩ (by decide +kernel) w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J1 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J1 1021)⟩
    (by decide +kernel : AvoidGate J1.a J1.d) get
theorem pay3 (w : Nat) (get : Get (O.at w)) : Transfer (J3.at w) :=
  Q19Exact.payExact (by decide +kernel : Q19Exact.checkLeaf J3) (by decide +kernel : Q19Exact.separate J3)
    (AutoRank.sound weights522 ⟨O.a,O.d,J3.a,J3.d⟩ (by decide +kernel) w)
    ⟨Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J3 167),Q19Exact.notPhase w (by decide +kernel : Q19Exact.neq J3 1021)⟩
    (by decide +kernel : AvoidGate J3.a J3.d) get
theorem front (g : Row) (w : Nat) : Converges (X (O.at w)) → Converges (X ((j g).at w)) := by
  by_cases h : g.src=0
  · have H := shift_meet (xp O) 53 (xp J1) 9 (by decide +kernel) w
    rw [xp_at,xp_at] at H
    simpa [j,h] using H
  · have H := shift_meet (xp O) 56 (xp J3) 10 (by decide +kernel) w
    rw [xp_at,xp_at] at H
    simpa [j,h] using H
theorem pay (g : Row) (w : Nat) (get : Get (O.at w)) : Transfer ((j g).at w) := by
  by_cases h : g.src=0
  · simpa [j,h] using pay1 w get
  · simpa [j,h] using pay3 w get
theorem paid_of_ok (g : Row) (h : ok g = true) (v : Nat)
    (get : Get ((lift O g).at v)) : Transfer ((lift O g).at v) := by
  have H := shift_meet (yp (lift (j g) g)) g.k (xp (lift J0 g)) g.l h v
  have Hy := shift_meet (yp J0) 7 (yp O) 36 (by decide +kernel) (g.r+2^g.b*v)
  rw [xp_at,yp_at,lift_at,lift_at] at H
  rw [yp_at,yp_at] at Hy
  rw [lift_at] at get ⊢
  let w := g.r+2^g.b*v
  exact fun Hx => Hy (NexoShared29Bank.paidJ w get (H (pay g w get (front g w Hx))))
theorem paid (g : Row) (h : g∈bank) (v : Nat)
    (get : Get ((lift O g).at v)) : Transfer ((lift O g).at v) :=
  paid_of_ok g (List.all_eq_true.mp bankOK g h) v get
#print axioms bankOK
#print axioms paid_of_ok
#print axioms paid
end NexoPaletteChainBank
