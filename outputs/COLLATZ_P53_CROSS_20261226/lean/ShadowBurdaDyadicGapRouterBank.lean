import ShadowBurdaDyadicGapRouter
namespace ShadowBurdaDyadicGapRouterBank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaDyadicGapReturnV2 (Gap)
set_option maxHeartbeats 5000000
inductive Paid : Nat → Nat → Prop where
| adjEven (p h c : Nat) (E : p+1=2^h*c) (odd : c%2=1) (ph : (3^h*c)%4=3) : Paid 1 (2*p)
| adjOdd (h b : Nat) (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (F : 3^h*b=f.root.at s) : Paid 1 (1+2*(4^h*b))
| threeOdd (t : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat)
    (F : t=f.root.at s) : Paid 3 (2*t+1)
| threeReturn (h b : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows) (s : Nat)
    (F : 3^h*b=f.root.at s) : Paid 3 (2*(4^h*b)+1)
| threeQuarter (h b : Nat) (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows)
    (s : Nat) (F : 3^h*b=f.root.at s) : Paid 3 (8*(4^h*b)+5)
| threeEvenOdd (v h c : Nat) (E : 3*v+3=2^h*c) (co : c%2=1) (ph : (3^h*c)%4=3) :
    Paid 3 (16*v+10)
| threeEvenEven (v h b : Nat) (E : 3*v=4^h*b)
    (f : ShadowBurdaGroup1Minus1.PairRow) (fm : f∈ShadowBurdaAdjacentEvenV2.rows) (s : Nat)
    (F : 3^h*b=f.root.at s) : Paid 3 (16*v+2)
| ninePositive (v : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 3*v+2=f.root.at s) : Paid 9 (16*v+12)
| nineNegative (v : Nat) (f : PairRow) (fm : f∈ShadowBurdaDyadicOddPort.rows)
    (s : Nat) (F : 9*v+3=f.root.at s) : Paid 9 (64*v+25)
theorem sound (c p : Nat) (H : Paid c p) : Gap c p := by
  cases H with
  | adjEven p h c E odd ph =>
    unfold Gap
    exact (ShadowBurdaAdjacentAdaptiveV3.adjacent p h c E odd ph).mpr
  | adjOdd h b f fm s F =>
    unfold Gap
    rw [show 1+2*(4^h*b)+1=2+2*(4^h*b) by omega]
    exact (ShadowBurdaAdjacentEvenV2.terminal h b f fm s F).mp
  | threeOdd t f fm s F =>
    unfold Gap
    rw [show 2*t+1+3=2*t+4 by omega]
    exact (ShadowBurdaDyadicSingleOdd.bankPort t f fm s F).mp
  | threeReturn h b f fm s F =>
    unfold Gap
    rw [show 2*(4^h*b)+1+3=2*(4^h*b)+4 by omega]
    exact (ShadowBurdaDyadicOddReturn.pair h b f fm s F).mp
  | threeQuarter h b f fm s F =>
    unfold Gap
    rw [show 8*(4^h*b)+5+3=8*(4^h*b)+8 by omega]
    exact (ShadowBurdaDyadicSingleOddQuarter.pair h b f fm s F).mp
  | threeEvenOdd v h c E co ph =>
    unfold Gap
    rw [show 16*v+10+3=16*v+13 by omega]
    exact (ShadowBurdaDyadicSingleOddEvenEnd.pairOdd v h c E co ph).mp
  | threeEvenEven v h b E f fm s F =>
    unfold Gap
    rw [show 16*v+2+3=16*v+5 by omega]
    exact (ShadowBurdaDyadicSingleOddEvenEnd.pairEven v h b E f fm s F).mp
  | ninePositive v f fm s F =>
    unfold Gap
    rw [show 16*v+12+9=16*v+21 by omega]
    exact (ShadowBurdaDyadicMultiOdd.gapThreeOdd v f fm s F).mp
  | nineNegative v f fm s F =>
    unfold Gap
    rw [show 64*v+25+9=64*v+34 by omega]
    exact (ShadowBurdaDyadicMultiOddNegative.pair v f fm s F).mp
theorem pay (p k c q : Nat) (L : orbit p k=q) (R : orbit (p+3) k=q+c)
    (P : Paid c q) : Gap 3 p :=
  ShadowBurdaDyadicGapRouter.pay p k c q L R (sound c q P)
theorem transfer (r : Row) (rm : r∈entries) (n j u p k c q : Nat) (hj : j<r.sep)
    (E : r.e.base.at n+1=2^j*u) (odd : u%2=1) (F : 3*u+1=2^(r.sep-j)*p)
    (L : orbit p k=q) (R : orbit (p+3) k=q+c) (P : Paid c q) : Transfer (r.e.root.at n) :=
  ShadowBurdaDyadicSingleOddEvenEnd.transfer r rm n j u p hj E odd F (pay p k c q L R P)
end ShadowBurdaDyadicGapRouterBank
