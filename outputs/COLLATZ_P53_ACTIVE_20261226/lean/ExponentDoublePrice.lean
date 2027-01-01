import ExponentPortfolioQ19
namespace ExponentDoubleSkip
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Rest28Triple (Get)
set_option maxHeartbeats 250000
set_option maxRecDepth 32768
def U : Prog := ⟨2^99,3*2^99⟩
def J1 : Prog := ⟨1296*U.a-27,1296*U.d⟩
def K : Prog := ⟨3^31*(U.a/2^36)-41,3^31*(U.d/2^36)⟩
def J : Prog := ⟨2^26*U.a-414253,2^26*U.d⟩
def L : Prog := ⟨3*U.a-1,3*U.d⟩
def R : Prog := ⟨243*U.a-1,243*U.d⟩

theorem price (p : Prog) (t org : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤2^26*U.a) (bd : p.d≤2^26*U.d)
    (budget : 11000*4^8*U.at t≤org) : NewDown org (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤2^26*U.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have pos : 0<U.at t := by
    exact Nat.lt_of_lt_of_le (by decide : 0<U.a) (Nat.le_add_right _ _)
  have small : 4096*(2*p.at t+1)<729*(2*org+1) := by omega
  have lo := Nat.mul_le_mul_right (2*org+1)
    (show 1 ≤ AutoRank.wt weights522 org from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 hi) (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

#print axioms price
end ExponentDoubleSkip
