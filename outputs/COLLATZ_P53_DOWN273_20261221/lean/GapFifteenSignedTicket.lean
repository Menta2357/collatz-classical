import GapFifteenSignedUnion
namespace GapFifteenSignedTicket
open CollatzCharacterBridge.CoberturaInverted
open GapSeven205ExteriorBase (Anchors)
open GapFifteenTwoNet (Book)
set_option maxHeartbeats 150000000

structure Gate where
  a : Nat
  d : Nat
  b : Nat
  e : Nat
  close : ∀ t, Transfer (b+e*t) → Transfer (a+d*t)

def gate0 : Gate := ⟨451407,6291456,38130,531441,GapFifteenSign16.close⟩
def gate1 : Gate := ⟨4697967,6291456,132279,177147,GapFifteenSignOne.close1⟩
def gate2 : Gate := ⟨89249583,100663296,471183,531441,GapFifteenSignOne.close2⟩

structure Ticket where
  book : Book
  gate : Gate
  t0 : Nat
  d : Nat
  u : Nat
  e : Nat
  fit : 15+96*(book.q+book.s*t0)=gate.a+gate.d*u
  slope : 96*(book.s*d)=gate.d*e
  fare : GapSeven205PeriodicPay.good (book.a+book.d*t0) (book.d*d)
     (gate.b+gate.e*u) (gate.e*e) = true

def val (r : Ticket) (t : Nat) : Nat := (r.book.a+r.book.d*r.t0)+(r.book.d*r.d)*t

private theorem fromBook (r : Book) (t : Nat) (h : Transfer (15+96*(r.q+r.s*t))) :
    Transfer (r.a+r.d*t) := by
  apply GapSevenPort.via (k:=r.k) (u:=7+48*(r.q+r.s*t))
  · rw [r.Xpath t]; omega
  · rw [r.Ypath t]; omega
  rw [show 1+2*(7+48*(r.q+r.s*t)) =15+96*(r.q+r.s*t) by omega]
  exact h

theorem close (r : Ticket) (h : Anchors) (t : Nat) : Transfer (val r t) := by
  have E : val r t = r.book.a+r.book.d*(r.t0+r.d*t) := by
    unfold val
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [E]
  apply fromBook
  have fit : 15 + 96 * (r.book.q + r.book.s * (r.t0 + r.d * t)) =
      r.gate.a + r.gate.d * (r.u + r.e * t) := by
    calc
      _ = (15+96*(r.book.q+r.book.s*r.t0))+(96*(r.book.s*r.d))*t := by
        simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
      _ = _ := by rw [r.fit,r.slope,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  rw [fit]
  apply r.gate.close
  have F : r.gate.b+r.gate.e*(r.u+r.e*t) = (r.gate.b+r.gate.e*r.u)+(r.gate.e*r.e)*t := by
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [F]
  exact GapSeven205PeriodicPay.direct h t r.fare

#print axioms close
end GapFifteenSignedTicket
