import PortV7ExteriorGuard
namespace PortV7WideMainChecks
open GapSkewFast103
open GapSeven205Compose (masks)
set_option maxHeartbeats 60000000
set_option maxRecDepth 16384

def boxes : List (Nat×Nat) := [(0,32),(16,64),(112,128),(8,32),(88,128),(120,128),(4,32),(20,64),(52,128),(12,16),(2,4),(1,8),(5,128),(37,128),(21,32),(13,16),(3,32),(19,64),(51,128),(11,16),(7,16),(15,32),(31,256),(159,2048),(671,1024),(415,1024),(95,128),(63,64)]
def AA (u : Nat) := 26897604577422333+45598946227126272*u
def FF (u : Nat) := 71970191520171+122009559759792*u
def GG (u : Nat) := 67395954381943+114254951251968*u
def CC (u : Nat) := 897599200604595+1521681143169024*u

def baseOK (b d : Nat) : Bool :=
  decide (AffineFlex b d) &&
  masks.all (fun p => decide (b%Nat.gcd d p.1 ≠ p.2%Nat.gcd d p.1)) &&
  decide (b%Nat.gcd d R107Adaptive.row.d ≠ R107Adaptive.row.a%Nat.gcd d R107Adaptive.row.d) &&
  PortV7ExteriorGuard.rows.all (fun r => decide (b%Nat.gcd d r.2 ≠ r.1%Nat.gcd d r.2))

def leafOK (a d b s : Nat) : Bool :=
  baseOK b s &&
  decide (b%Nat.gcd s 2048 ≠ 73%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 2048 ≠ 85%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 49152 ≠ 1107%Nat.gcd s 49152) &&
  decide (b%Nat.gcd s 219122084616339456 ≠ 88448257512461395%Nat.gcd s 219122084616339456) &&
  decide (b%Nat.gcd s 2048 ≠ 1107%Nat.gcd s 2048) &&
  decide (b%Nat.gcd s 2048 ≠ 1021%Nat.gcd s 2048) &&
  AutoRank.check P53Balance.weights522 ⟨a,d,b,s⟩

def rowOK (p : Nat×Nat) : Bool :=
  let (r,m) := p
  let a := AA r
  let d := 45598946227126272*m
  baseOK a d && decide (a%2048=1021 ∧ d%2048=0) &&
  leafOK a d (FF r) (122009559759792*m) &&
  leafOK a d (GG r) (114254951251968*m) &&
  leafOK a d (CC r) (1521681143169024*m)

theorem tablePASS : boxes.all rowOK = true := by decide +kernel
end PortV7WideMainChecks

