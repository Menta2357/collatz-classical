import P53RankRebase
import P53ThreeOldRankCore

namespace P53Flex

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH Down weight rank)

set_option maxHeartbeats 3000000

def AffineFlex (b s : Nat) : Prop :=
  0<b ∧
  b%Nat.gcd s 2≠0%Nat.gcd s 2 ∧
  b%Nat.gcd s 3≠2%Nat.gcd s 3 ∧
  b%Nat.gcd s 2048≠2047%Nat.gcd s 2048 ∧
  b%Nat.gcd s 32≠15%Nat.gcd s 32 ∧
  b%Nat.gcd s 2048≠1585%Nat.gcd s 2048 ∧
  b%Nat.gcd s 196608≠45%Nat.gcd s 196608 ∧
  b%Nat.gcd s 128≠103%Nat.gcd s 128 ∧
  b%Nat.gcd s 54≠9%Nat.gcd s 54 ∧
  b%Nat.gcd s 256≠205%Nat.gcd s 256 ∧
  b%Nat.gcd s 512≠343%Nat.gcd s 512 ∧
  b%Nat.gcd s 2048≠443%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠797%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1387%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1431%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1563%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1917%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠683%Nat.gcd s 2048 ∧
  b%Nat.gcd s 2048≠1365%Nat.gcd s 2048 ∧
  b%Nat.gcd s 1179648≠771%Nat.gcd s 1179648

instance (b s : Nat) : Decidable (AffineFlex b s) := by
  unfold AffineFlex
  infer_instance

theorem affineFlex (b s t : Nat) (h : AffineFlex b s) : FlexSafe (b+s*t) := by
  rcases h with ⟨hb,odd,three,dyadic,no15,no58,no45,no103,no54,no205,no343,no443,no797,no1387,no1431,no1563,no1917,noA,noG,noD⟩
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P53Three.affineAvoid (t:=t) odd
  · exact P53Three.affineAvoid (t:=t) three
  · exact P53Three.affineAvoid (t:=t) dyadic
  · exact P53Three.affineAvoid (t:=t) no15
  · exact P53Three.affineAvoid (t:=t) no58
  · exact P53Three.affineAvoid (t:=t) no45
  · exact P53Three.affineAvoid (t:=t) no103
  · exact P53Three.affineAvoid (t:=t) no54
  · exact P53Three.affineAvoid (t:=t) no205
  · exact P53Three.affineAvoid (t:=t) no343
  · exact P53Three.affineAvoid (t:=t) no443
  · exact P53Three.affineAvoid (t:=t) no797
  · exact P53Three.affineAvoid (t:=t) no1387
  · exact P53Three.affineAvoid (t:=t) no1431
  · exact P53Three.affineAvoid (t:=t) no1563
  · exact P53Three.affineAvoid (t:=t) no1917
  · exact P53Three.affineAvoid (t:=t) noA
  · exact P53Three.affineAvoid (t:=t) noG
  · exact P53Three.affineAvoid (t:=t) noD

theorem weightOne {i : Nat} (h : FlexSafe i) : weight i=1 := by
  simp [weight,h.noA,h.noG,h.noD]

theorem payAffine {a da b db : Nat} (t : Nat)
    (ih : IH (a+da*t)) (hf : FlexSafe (b+db*t))
    (h0 : 4096*(2*b+1)<729*(2*a+1))
    (h1 : 4096*db≤729*da) : Transfer (b+db*t) := by
  have down : Down (a+da*t) (b+db*t) :=
    P53Three.oldBound a da b db 1 1 t (P53Three.lowerOne _)
      (Nat.le_of_eq (weightOne hf)) h0 h1
  exact pay ih hf down

end P53Flex
