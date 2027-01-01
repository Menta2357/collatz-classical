import ShadowOrientedNarrowPhase1Family
import ShadowOrientedNarrowHistoricalFamilies
namespace ShadowOrientedNarrowResidualV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

theorem ternary (n : Nat) (hn : 0<n) :
    ∃ q c : Nat, 0<c ∧ c%3≠0 ∧ n=3^q*c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%3=0
    · have R : n=3*(n/3) := by omega
      have P : 0<n/3 := by omega
      have L : n/3<n := by omega
      obtain ⟨q,c,hc,prim,E⟩:=ih (n/3) L P
      refine ⟨q+1,c,hc,prim,?_⟩
      calc
        n = 3*(n/3) := R
        _ = 3*(3^q*c) := congrArg (fun x : Nat => 3*x) E
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
    · exact ⟨0,n,hn,h,by simp⟩

/-- All surviving minimum discrepancies belong to this explicit domain.
The old range523 active residual is unchanged. No exhaustiveness of exits
inside these remaining signatures is asserted. -/
def Residual (a : Nat) (r : Bool) : Prop :=
  ShadowOrientedPrice43DiscountAtlasV2.atlasCovered a r=false ∧
  (∀ t, a≠17+72*t) ∧
  (if r then ∀ t, a≠1521+3456*t else ∀ t, a≠9+216*t) ∧
  (∃ q c : Nat, 0<c ∧ c%3≠0 ∧ 4*a+3=3^q*c ∧
    if r then q≤10 ∧ ¬(2≤q ∧ (2^q*c)%9=8 ∧ (9*a+7)%512=0)
    else q≤5 ∧ ¬(1≤q ∧ (2^q*c)%3=2)) ∧
  (r=false → (∀ n c : Nat, 0<c → 3*X a+1=2^(n+11)*c → (3^(n+6)*c)%4≠3) ∧
    (∀ n k c : Nat, 6≤k → 0<c → n+11=3*k+3 →
      3*X a+1=2^(n+11)*c → (3^(n+6)*c)%4=1 → (27*9^k*c)%32≠23))

theorem necessary {a : Nat} {r : Bool} (LM : WMin a r) : Residual a r := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases h : ShadowOrientedPrice43DiscountAtlasV2.atlasCovered a r
    · rfl
    · exact False.elim (retain h LM)
  · intro t h
    subst a
    exact ShadowOrientedNarrowHistoricalFamilies.broad17 t r LM
  · cases r
    · simp only [Bool.false_eq_true,if_false]
      intro t h; subst a
      exact ShadowOrientedNarrowHistoricalFamilies.broad9Forward t LM
    · simp only [if_true]
      intro t h; subst a
      exact ShadowOrientedNarrowHistoricalFamilies.broad9Reverse t LM
  · obtain ⟨q,c,hc,prim,E⟩ := ternary (4*a+3) (by omega)
    refine ⟨q,c,hc,prim,E,?_⟩
    cases r
    · simp only [Bool.false_eq_true,if_false]
      refine ⟨?_,?_⟩
      · apply Classical.byContradiction
        intro hp
        exact ShadowOrientedNarrowHistoricalFamilies.deepForward (by omega) hc E.symm LM
      · intro H
        exact ShadowOrientedNarrowHistoricalFamilies.onePayForward H.1 hc E.symm H.2 LM
    · simp only [if_true]
      refine ⟨?_,?_⟩
      · apply Classical.byContradiction
        intro hp
        exact ShadowOrientedNarrowHistoricalFamilies.deepReverse (by omega) hc E.symm LM
      · intro H
        exact ShadowOrientedNarrowHistoricalFamilies.moderateReverse H.1 hc E.symm H.2.1 H.2.2 LM
  · intro orientation
    subst r
    constructor
    · intro n c hc high phase
      exact excludePhase3 hc high phase LM
    · intro n k c hk hc height high phase vphase
      exact ShadowOrientedNarrowPhase1Family.exclude hk hc height high phase vphase LM

theorem sufficientRemaining (close : ∀ a r, Residual a r → ¬WMin a r) :
    ∀ n : Nat, 0<n → Converges n := by
  apply ShadowOrientedPrice43NarrowDual.sufficient
  intro a r LM
  exact close a r (necessary LM) LM
end ShadowOrientedNarrowResidualV2
