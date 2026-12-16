import P5R3S5

namespace CollatzCharacterBridge.A2MixedPairRecharge

open A2Header (Physical)
open StagedCylinder (Segment)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- The affine relation with odd endpoints realizes exactly the word (2,1). -/
theorem pair_physical {x y : Nat} (hx : 0<x) (hxo : x%2=1)
    (hy : 0<y) (hyo : y%2=1) (book : 9*x+7=8*y) :
    Segment x y 2 3 7 := by
  let z := (3*x+1)/4
  have hz : 0<z := by dsimp [z]; omega
  have hzo : z%2=1 := by dsimp [z]; omega
  have first : 3*x+1=4*z := by dsimp [z]; omega
  have second : 3*z+1=2*y := by omega
  have e1 : Physical x 1 2 z := Physical.edge hx hxo hz hzo (by decide) first
  have e2 : Physical z 1 1 y := Physical.edge hz hzo hy hyo (by decide) second
  refine ⟨by simpa only [Nat.reduceAdd] using Physical.append e1 e2,?_⟩
  change 8*y=9*x+7
  exact book.symm

/-- Odd cofactors record exact, not merely lower, two-adic reserves. -/
theorem certified_recharge {x y r u h : Nat}
    (hx : 0<x) (hxo : x%2=1) (hy : 0<y) (hyo : y%2=1)
    (book : 9*x+7=8*y) (hu : u%2=1) (hh : h%2=1)
    (source : x+5=2*u) (target : y+5=2^r*h) :
    Segment x y 2 3 7 ∧
      (2∣x+5 ∧ ¬4∣x+5) ∧ (2^r∣y+5 ∧ ¬2^(r+1)∣y+5) := by
  have src := P5R3S5.exact_reserve (u:=1) hu source
  exact ⟨pair_physical hx hxo hy hyo book,src,P5R3S5.exact_reserve hh target⟩

/-- This consumer appends the physical pair without resetting the original
source or discarding its previous additive. It makes no descent claim. -/
theorem transport_recharge {N x y j S B r u h : Nat}
    (fromN : Segment N x j S B)
    (hx : 0<x) (hxo : x%2=1) (hy : 0<y) (hyo : y%2=1)
    (book : 9*x+7=8*y) (hu : u%2=1) (hh : h%2=1)
    (source : x+5=2*u) (target : y+5=2^r*h) :
    Segment N y (j+2) (S+3) (9*B+7*2^S) ∧ orbit N (j+2)=y ∧
      (2∣x+5 ∧ ¬4∣x+5) ∧ (2^r∣y+5 ∧ ¬2^(r+1)∣y+5) := by
  have cert := certified_recharge hx hxo hy hyo book hu hh source target
  have full : Segment N y (j+2) (S+3) (9*B+7*2^S) := by
    simpa only [show (3:Nat)^2=9 by decide] using P5R3S5.transport fromN cert.1
  exact ⟨full,A2Header.physical_endpoint full.physical,cert.2⟩

/-- Decimal repunit. This avoids an unproved modular inverse or a division
whose integrality would be hidden in the witness construction. -/
def rep10 : Nat → Nat
  | 0 => 0
  | n+1 => 10*rep10 n+1

private theorem rep10_book (n : Nat) : 9*rep10 n+1=10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep10,Nat.pow_succ]
    omega

def h (n k : Nat) : Nat := 2*5^(n+4)+9+18*k
def u (n k : Nat) : Nat := rep10 (n+4)+2^(n+3)+2^(n+4)*k
def X (n k : Nat) : Nat := 2*u n k-5
def Y (n k : Nat) : Nat := 2^(n+1)*h n k-5

private theorem h_odd (n k : Nat) : h n k%2=1 := by dsimp [h]; omega

private theorem u_odd (n k : Nat) : u n k%2=1 := by
  have p3 : (2:Nat)^(n+3)=2*2^(n+2) := by rw [Nat.pow_succ]; ac_rfl
  have p4 : (2:Nat)^(n+4)=2*2^(n+3) := by rw [Nat.pow_succ]; ac_rfl
  change (10*rep10 (n+3)+1+2^(n+3)+2^(n+4)*k)%2=1
  rw [p4,p3]
  simp only [Nat.mul_assoc]
  omega

private theorem u_large (n k : Nat) : 4≤u n k := by
  have hp : 0<(2:Nat)^n := Nat.pow_pos (by decide)
  have scale : (2:Nat)^(n+3)=8*2^n := by
    rw [Nat.pow_add]
    simp only [show (2:Nat)^3=8 by decide]
    ac_rfl
  dsimp [u]
  rw [scale]
  omega

private theorem target_large (n k : Nat) : 9≤2^(n+1)*h n k := by
  have hp : 1≤(2:Nat)^(n+1) := by
    have ht : 0<(2:Nat)^(n+1) := Nat.pow_pos (by decide)
    omega
  have hh : 9≤h n k := by dsimp [h]; omega
  have bound := Nat.mul_le_mul hp hh
  simpa only [Nat.one_mul] using bound

private theorem cofactor_book (n k : Nat) : 9*u n k+1=2^(n+3)*h n k := by
  have rep := rep10_book (n+4)
  have prod : (2:Nat)^(n+4)*5^(n+4)=10^(n+4) := by
    rw [←Nat.mul_pow]
  have scale : (2:Nat)^(n+4)=2*2^(n+3) := by rw [Nat.pow_succ]; ac_rfl
  have hprod : 2^(n+3)*(2*5^(n+4))=10^(n+4) := by
    rw [←prod,scale]
    ac_rfl
  dsimp [u,h]
  simp only [Nat.mul_add]
  rw [hprod,scale]
  simp only [Nat.mul_assoc] at *
  rw [show (2:Nat)^(n+3)*(18*k)=18*(2^(n+3)*k) by ac_rfl]
  omega

/-- Explicit infinite family for each requested reserve r=n+1. Parameter k
changes the original source; it is not an infinite orbit of a fixed source. -/
theorem family_certificate (n k : Nat) :
    0<X n k ∧ X n k%2=1 ∧ 0<Y n k ∧ Y n k%2=1 ∧
      u n k%2=1 ∧ h n k%2=1 ∧
      X n k+5=2*u n k ∧ Y n k+5=2^(n+1)*h n k ∧
      Segment (X n k) (Y n k) 2 3 7 := by
  have hu := u_large n k
  have ht := target_large n k
  have huodd := u_odd n k
  have hodd := h_odd n k
  have sx : X n k+5=2*u n k := by dsimp [X]; omega
  have ty : Y n k+5=2^(n+1)*h n k := by dsimp [Y]; omega
  have hx : 0<X n k := by dsimp [X]; omega
  have hxo : X n k%2=1 := by omega
  have hy : 0<Y n k := by dsimp [Y]; omega
  have hyo : Y n k%2=1 := by
    rw [Nat.pow_succ] at ty
    have ev : 2^n*2*h n k=2*(2^n*h n k) := by ac_rfl
    rw [ev] at ty
    omega
  have cofactor := cofactor_book n k
  have scale : (2:Nat)^(n+3)=4*2^(n+1) := by
    rw [show n+3=(n+1)+2 by omega,Nat.pow_add]
    ac_rfl
  rw [scale,Nat.mul_assoc,←ty] at cofactor
  have book : 9*X n k+7=8*Y n k := by omega
  exact ⟨hx,hxo,hy,hyo,huodd,hodd,sx,ty,pair_physical hx hxo hy hyo book⟩

/-- Exact recharge to every positive exponent, with physical word (2,1). -/
theorem exists_recharge (r : Nat) (hr : 1≤r) :
    ∃ x y u h : Nat, 0<x ∧ x%2=1 ∧ 0<y ∧ y%2=1 ∧
      u%2=1 ∧ h%2=1 ∧ x+5=2*u ∧ y+5=2^r*h ∧ Segment x y 2 3 7 := by
  have cert := family_certificate (r-1) 0
  rw [show r-1+1=r by omega] at cert
  exact ⟨X (r-1) 0,Y (r-1) 0,u (r-1) 0,h (r-1) 0,cert⟩

/-- The explicit family remains compatible with an already supplied history
from any fixed N. No existence of such a history is asserted. -/
theorem family_transport (n k : Nat) {N j S B : Nat}
    (fromN : Segment N (X n k) j S B) :
    Segment N (Y n k) (j+2) (S+3) (9*B+7*2^S) ∧ orbit N (j+2)=Y n k ∧
      (2∣X n k+5 ∧ ¬4∣X n k+5) ∧
      (2^(n+1)∣Y n k+5 ∧ ¬2^(n+2)∣Y n k+5) := by
  obtain ⟨hx,hxo,hy,hyo,hu,hh,sx,ty,seg⟩ := family_certificate n k
  have book : 9*X n k+7=8*Y n k := by
    simpa only [show (2:Nat)^3=8 by decide,show (3:Nat)^2=9 by decide] using seg.book.symm
  exact transport_recharge fromN hx hxo hy hyo book hu hh sx ty

end CollatzCharacterBridge.A2MixedPairRecharge
