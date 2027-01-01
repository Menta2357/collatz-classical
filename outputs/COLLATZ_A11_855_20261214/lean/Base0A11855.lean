import CollatzResidualBase0Rank0A11Cut205
import Base0Rank2Partial

namespace Base0A11855

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def a (t : Nat) := 343+512*t
def b (t : Nat) := 4642+6912*t

def Remaining0 : Prop :=
  ∀ i, CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i →
    ¬CollatzResidualBase0Rank0A11Favorable.Removed i →
    i%2048≠443 → i%256≠205 → i%512≠343 → Transfer i

theorem b_greater (t : Nat) : a t < b t := by unfold a b; omega

private theorem pathConv {x y k o B : Nat} {w : String}
    (p : Path x k y o B w) : Converges x ↔ Converges y := by
  have shift := converges_shift x k
  rw [p.1] at shift
  exact shift.symm

private theorem meeting {x y m k l o p B C : Nat} {u v : String}
    (left : Path x k m o B u) (right : Path y l m p C v) :
    Converges x ↔ Converges y :=
  (pathConv left).trans (pathConv right).symm

private theorem transport {x y m k l ox oy bx by' : Nat} {wx wy : String}
    (left : Path x k m ox bx wx) (right : Path y l m oy by' wy)
    (hx : Converges x) : Converges y :=
  (meeting left right).mp hx

theorem aX (t : Nat) :
    Path (X (a t)) 3 (3482+5184*t) 3 19 "OOO" := by
  have book : Path 1031 3 3482 3 19 "OOO" := by unfold Path; decide +kernel
  rw [show X (a t)=1031+1536*t by unfold X a; omega]
  exact liftAffine (z:=192) book (by decide) (by decide) t

theorem bX (t : Nat) :
    Path (X (b t)) 2 (3482+5184*t) 0 0 "EE" := by
  have book : Path 13928 2 3482 0 0 "EE" := by unfold Path; decide +kernel
  rw [show X (b t)=13928+20736*t by unfold X b; omega]
  exact liftAffine (z:=5184) book (by decide) (by decide) t

theorem aY (t : Nat) :
    Path (Y (a t)) 9 (1469+2187*t) 4 367 "OEOEOEEEO" := by
  have book : Path 9281 9 1469 4 367 "OEOEOEEEO" := by unfold Path; decide +kernel
  rw [show Y (a t)=9281+13824*t by unfold Y a; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

theorem bY (t : Nat) :
    Path (Y (b t)) 8 (1469+2187*t) 1 2 "EOEEEEEE" := by
  have book : Path 125354 8 1469 1 2 "EOEEEEEE" := by unfold Path; decide +kernel
  rw [show Y (b t)=125354+186624*t by unfold Y b; omega]
  exact liftAffine (z:=729) book (by decide) (by decide) t

theorem transferViaB (t : Nat) (pb : Transfer (b t)) : Transfer (a t) := by
  intro hx
  have hb := (meeting (aX t) (bX t)).mp hx
  exact (meeting (bY t) (aY t)).mp (pb hb)

def u0 (t : Nat) := 74296+110592*t

def u1 (t : Nat) := 594373+884736*t

def u2 (t : Nat) := 64192372+95551488*t

def u3 (t : Nat) := 37147+55296*t

def u4 (t : Nat) := 594363+884736*t

def u5 (t : Nat) := 1188697+1769472*t

def u6 (t : Nat) := 27859+41472*t

def u7 (t : Nat) := 18571+27648*t

def u8 (t : Nat) := 83572+124416*t

def u9 (t : Nat) := 74284+110592*t

def u10 (t : Nat) := 1188552+1769472*t

def u11 (t : Nat) := 1128196+1679616*t

def u12 (t : Nat) := 222852+331776*t

theorem transferBOfAux (t : Nat)
    (p0 : Transfer (u0 t))
    (p1 : Transfer (u1 t))
    (p2 : Transfer (u2 t))
    (p3 : Transfer (u3 t))
    (p4 : Transfer (u4 t))
    (p5 : Transfer (u5 t))
    (p6 : Transfer (u6 t))
    (p7 : Transfer (u7 t))
    (p8 : Transfer (u8 t))
    (p9 : Transfer (u9 t))
    (p10 : Transfer (u10 t))
    (p11 : Transfer (u11 t))
    (p12 : Transfer (u12 t))
    : Transfer (b t) := by
  have start : b t=34+192*(24+36*t) := by unfold b; omega
  rw [start]
  intro hx
  have eq0 : u0 t=568+3072*(24+36*t) := by unfold u0; omega
  have h0 := (eq0.symm ▸ p0) (transport
    (Base0Rank2Partial.r34L0 (24+36*t))
    (Base0Rank2Partial.r34R0 (24+36*t)) hx)
  have eq1 : u1 t=4549+24576*(24+36*t) := by unfold u1; omega
  have h1 := (eq1.symm ▸ p1) (transport
    (Base0Rank2Partial.r34L1 (24+36*t))
    (Base0Rank2Partial.r34R1 (24+36*t)) h0)
  have eq2 : u2 t=491380+2654208*(24+36*t) := by unfold u2; omega
  have h2 := (eq2.symm ▸ p2) (transport
    (Base0Rank2Partial.r34L2 (24+36*t))
    (Base0Rank2Partial.r34R2 (24+36*t)) h1)
  have eq3 : u3 t=283+1536*(24+36*t) := by unfold u3; omega
  have h3 := (eq3.symm ▸ p3) (transport
    (Base0Rank2Partial.r34L3 (24+36*t))
    (Base0Rank2Partial.r34R3 (24+36*t)) h2)
  have eq4 : u4 t=4539+24576*(24+36*t) := by unfold u4; omega
  have h4 := (eq4.symm ▸ p4) (transport
    (Base0Rank2Partial.r34L4 (24+36*t))
    (Base0Rank2Partial.r34R4 (24+36*t)) h3)
  have eq5 : u5 t=9049+49152*(24+36*t) := by unfold u5; omega
  have h5 := (eq5.symm ▸ p5) (transport
    (Base0Rank2Partial.r34L5 (24+36*t))
    (Base0Rank2Partial.r34R5 (24+36*t)) h4)
  have eq6 : u6 t=211+1152*(24+36*t) := by unfold u6; omega
  have h6 := (eq6.symm ▸ p6) (transport
    (Base0Rank2Partial.r34L6 (24+36*t))
    (Base0Rank2Partial.r34R6 (24+36*t)) h5)
  have eq7 : u7 t=139+768*(24+36*t) := by unfold u7; omega
  have h7 := (eq7.symm ▸ p7) (transport
    (Base0Rank2Partial.r34L7 (24+36*t))
    (Base0Rank2Partial.r34R7 (24+36*t)) h6)
  have eq8 : u8 t=628+3456*(24+36*t) := by unfold u8; omega
  have h8 := (eq8.symm ▸ p8) (transport
    (Base0Rank2Partial.r34L8 (24+36*t))
    (Base0Rank2Partial.r34R8 (24+36*t)) h7)
  have eq9 : u9 t=556+3072*(24+36*t) := by unfold u9; omega
  have h9 := (eq9.symm ▸ p9) (transport
    (Base0Rank2Partial.r34L9 (24+36*t))
    (Base0Rank2Partial.r34R9 (24+36*t)) h8)
  have eq10 : u10 t=8904+49152*(24+36*t) := by unfold u10; omega
  have h10 := (eq10.symm ▸ p10) (transport
    (Base0Rank2Partial.r34L10 (24+36*t))
    (Base0Rank2Partial.r34R10 (24+36*t)) h9)
  have eq11 : u11 t=8452+46656*(24+36*t) := by unfold u11; omega
  have h11 := (eq11.symm ▸ p11) (transport
    (Base0Rank2Partial.r34L11 (24+36*t))
    (Base0Rank2Partial.r34R11 (24+36*t)) h10)
  have eq12 : u12 t=1668+9216*(24+36*t) := by unfold u12; omega
  have h12 := (eq12.symm ▸ p12) (transport
    (Base0Rank2Partial.r34L12 (24+36*t))
    (Base0Rank2Partial.r34R12 (24+36*t)) h11)
  exact transport (Base0Rank2Partial.r34L13 (24+36*t))
    (Base0Rank2Partial.r34R13 (24+36*t)) h12

end Base0A11855
