import NexoRest51
import ShadowPriorOrderedPair

namespace K2T1Local
open K2Origin112 K2Period NexoRest51
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank weights522 NewDown)
open TailBudget (Slack)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192

def labelOne (z : Nat) := NexoMatch42.label NexoBase43.v 1 z
def B : Nat := 2^1456
def budget : Nat := ((B*2^54)*2^36)*(2^36*14285965)

theorem phase72 (z : Nat) : labelOne z%96=72 := by
  have e := K2Cone108.residue 1 466922633797570748712 (by decide +kernel) (by decide +kernel) z
  change K2Cone108.J 1 z%96=72
  rw [←Nat.mod_mod_of_dvd _ (by decide : 96 ∣ Q),e]

private theorem sizeAlg (i a b u P R : Nat) (base:(9*i+7)*2^99=P*u+R)
    (lo :9*a*2^(99+1645)<P) (hi:(9*(b+1)*2^1645+7)*2^99<R) :
    2^1645*(a*u+b+1)<i := by
  have mul := Nat.mul_le_mul_right u (Nat.le_of_lt lo)
  rw [Nat.mul_right_comm (9*a) (2^(99+1645)) u, Nat.mul_assoc 9 a u] at mul
  omega

theorem size (i z : Nat) (root : Root i z) : 2^1645*(labelOne z+1)<i := by
  apply sizeAlg i (NexoMatch42.row 1).1 (NexoMatch42.row 1).2 (NexoBase43.v z)
    NexoMatch42.C NexoMatch42.D _ (by decide +kernel) (by decide +kernel)
  unfold Root at root
  rw [root,←Nat.pow_add,←NexoBase43.base]
  congr 1
  unfold K2Period.exp
  have hb : m0≥5335 := by decide +kernel
  omega

theorem rankGap (i a : Nat) (small : 2^1645*(a+1)<i) : 2^1609*newRank a < newRank i := by
  have ub : newRank a ≤ 2^36*(2*a+1) := Nat.mul_le_mul_right _ (TailSlack512.weightBound a)
  have lb : 1*(2*i+1) ≤ newRank i :=
    Nat.mul_le_mul_right _ (AutoRank.baseBound (fun g => decide (i%g.m=g.r)) weights522)
  omega

theorem slack (i z : Nat) (root : Root i z) : Slack budget i (labelOne z) := by
  have h := rankGap i _ (size i z root)
  have step : 4096*budget ≤ 729*2^1609 := by decide +kernel
  unfold Slack
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ step)
    (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left h (by decide))

theorem get (rem : Outside) (i : Nat) (ih : Below Corridor i) : Rest28Triple.Get i := by
  intro j live off down
  apply K2Band.cone Corridor NexoRest51.phase (NexoRest51.extra rem) i ih j live
    (fun p => off (.inl p))
  unfold NewDown at down
  omega

theorem bounded (z : Nat) : TailEvenCleanDirect.BoundedClean 14285965 (labelOne z) := by
  have e : labelOne z=72+96*(labelOne z/96) := by
    symm
    exact (congrArg (fun x => x+96*(labelOne z/96)) (phase72 z).symm).trans (Nat.mod_add_div _ _)
  rw [e]
  exact TailEvenCleanDirect.transfer72_96 _

theorem pair (rem : Outside) (i z : Nat) (root : Root i z) (ih : Below Corridor i)
    (bad : ¬ Transfer (labelOne z)) : ShadowPriorOrderedPair.Frontier B i := by
  have g := get rem i ih
  apply ShadowPriorOrderedPair.ofPrior B i (by decide +kernel) g
  apply Shadow54PriorFrontier.reduce B i
  exact TailCleanLast54.fromEven (B*2^54) 14285965 i (labelOne z) (by decide +kernel)
    g (slack i z root) (bounded z) bad

theorem wall (rem : Outside) (i z : Nat) (root : Root i z) (ih : Below Corridor i)
    (bad : ¬ Transfer (NexoMatch42.label NexoBase43.v 1 z)) :
    ∃ k, TailSmallOrbitFrontier.Wall k ∧ ¬TailCleanLast54.Prior k ∧
      ¬ShadowPriorRanked.Strict54 k ∧ ¬(16384 ∣ k+2) ∧ Slack (2^1456) i k ∧
      ¬Transfer k ∧ ∃ j, TailEvenCleanDirect.Clean j ∧ TailCleanLast54.Prior j ∧
      Slack (2^1456) i j ∧ ¬Transfer j ∧ newRank k < newRank j := by
  obtain ⟨j,k,cl,pr,sj,bj,lt,sk,bk,np,w,ns,nd⟩ := pair rem i z root ih bad
  exact ⟨k,w,np,ns,nd,sk,bk,j,cl,pr,sj,bj,lt⟩
end K2T1Local
