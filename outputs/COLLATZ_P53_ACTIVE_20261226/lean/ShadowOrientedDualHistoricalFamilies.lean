import ShadowOrientedDualPhase1Family
import ShadowOrientedModerateReverse
import ShadowOrientedTernaryBroad17
import ShadowOrientedTernaryBroad9
namespace ShadowOrientedDualHistoricalFamilies
open ShadowOrientedPrice43DualDiscount ShadowOrientedMinimum
open CollatzCharacterBridge.CoberturaInverted

theorem revScore {a : Nat} (h : a%3≠2) : ShadowOrientedPrice43DualDiscount.score a true=4*value a true := by
  simp [ShadowOrientedPrice43DualDiscount.score,value,h]
theorem revScoreOdd {a : Nat} (h : a%2=1) : ShadowOrientedPrice43DualDiscount.score a true=4*value a true := by
  have E : a%8192≠5460 := by omega
  simp [ShadowOrientedPrice43DualDiscount.score,value,E]
theorem fwdScore {a : Nat} (h : a%8≠7) : ShadowOrientedPrice43DualDiscount.score a false=4*value a false := by
  have E : a%8192≠8191 := by omega
  simp [ShadowOrientedPrice43DualDiscount.score,value,E]
theorem qRevScore {a q c : Nat} (hq : 1≤q) (eq : 3^q*c=4*a+3) :
    ShadowOrientedPrice43DualDiscount.score a true=4*value a true := by
  apply revScore
  have E : 3^q*c%3=0 := by
    have H : 3^q=3*3^(q-1) := by
      calc
        _ = 3^(1+(q-1)) := congrArg (fun x : Nat => 3^x) (by omega)
        _ = _ := by rw [Nat.pow_add]
    rw [H,Nat.mul_assoc]; simp
  rw [eq] at E
  omega
theorem moderateReverse {a q c : Nat} (hq : 2≤q) (hc : 0<c)
    (eq : 3^q*c=4*a+3) (phase : (2^q*c)%9=8) (h : (9*a+7)%512=0) :
    ¬WMin a true := by
  intro LM
  exact ShadowOrientedModerateReverse.exclude hq hc eq phase h
    (physical LM (qRevScore (by omega) eq))
theorem deepReverse {a q c : Nat} (hq : 11≤q) (hc : 0<c) (eq : 3^q*c=4*a+3) :
    ¬WMin a true := by
  intro LM
  exact ShadowOrientedTernaryDeepCutOpt.excludeOpt hc eq true hq
    (physical LM (qRevScore (by omega) eq))
theorem broad17 (t : Nat) (r : Bool) : ¬WMin (17+72*t) r := by
  intro LM
  apply ShadowOrientedTernaryBroad17.exclude t r
  apply physical LM
  cases r
  · exact fwdScore (by omega)
  · exact revScoreOdd (by omega)
theorem broad9Forward (t : Nat) : ¬WMin (9+216*t) false := by
  intro LM
  exact ShadowOrientedTernaryBroad9.forward t (physical LM (fwdScore (by omega)))
theorem broad9Reverse (t : Nat) : ¬WMin (1521+3456*t) true := by
  intro LM
  exact ShadowOrientedTernaryBroad9.reverse t (physical LM (revScoreOdd (by omega)))
end ShadowOrientedDualHistoricalFamilies
