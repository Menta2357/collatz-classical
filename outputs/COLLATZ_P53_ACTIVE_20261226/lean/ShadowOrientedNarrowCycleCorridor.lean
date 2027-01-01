import ShadowOrientedNarrowCycleQ6ExternalV2
namespace ShadowOrientedNarrowCycleCorridor
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted
set_option maxHeartbeats 1500000

private theorem twoNonzero (q : Nat) : (2^q)%3≠0 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    have H : 2^q%3=1 ∨ 2^q%3=2 := by omega
    rcases H with H|H <;> rw [H] <;> decide

private theorem phaseOne {q d : Nat} (hd : d%3≠0)
    (h : (2^q*d)%3≠2) : (2^q*d)%3=1 := by
  have P := twoNonzero q
  have A : 2^q%3=1 ∨ 2^q%3=2 := by omega
  have B : d%3=1 ∨ d%3=2 := by omega
  rw [Nat.mul_mod] at h ⊢
  rcases A with A|A <;> rcases B with B|B <;> rw [A,B] at h ⊢ <;> omega

/-- All surviving minima in this particular q=0 corridor have a low
authentic ternary valuation of the contracted child and its phase 1.
This is a necessary signature, not a proof of absence. -/
theorem necessary {a h c : Nat} (LM : WMin a false) (hc : 0<c)
    (origin : a+1=9*(2^h*c)) (ternary : (2^h*c)%3=2)
    (phase : (3^(h+3)*c)%4=1 ∨ (3^(h+3)*c)%4=3) :
    ∃ q d : Nat, 1≤q ∧ q≤5 ∧ 0<d ∧ d%3≠0 ∧
      3^q*d=4*(8*(2^h*c)-1)+3 ∧ (2^q*d)%3=1 := by
  let z:=2^h*c
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  change z%3=2 at ternary
  let b:=8*z-1
  obtain ⟨q,d,hd,prim,E⟩:=ShadowOrientedNarrowResidualV2.ternary (4*b+3) (by omega)
  have E' : 3^q*d=4*(8*(2^h*c)-1)+3 := E.symm
  have hq : 1≤q := by
    apply Classical.byContradiction
    intro ht
    have Q : q=0 := by omega
    rw [Q,Nat.pow_zero,Nat.one_mul] at E
    unfold b at E
    omega
  have low : q≤5 := by
    apply Classical.byContradiction
    intro ht
    by_cases H : q=6
    · have E6 : 3^6*d=4*(8*(2^h*c)-1)+3 := by rw [←H]; exact E'
      exact ShadowOrientedNarrowCycleQ6ExternalV2.exclude hc origin ternary phase ⟨d,hd,E6⟩ LM
    · exact ShadowOrientedNarrowCycleDeepExternal.exclude hc origin ternary phase
        ⟨q,d,by omega,hd,E'⟩ LM
  have P : (2^q*d)%3≠2 := by
    intro p
    exact ShadowOrientedNarrowCycleExternal.exclude hc origin ternary phase (Or.inr ⟨q,d,hq,hd,E',p⟩) LM
  exact ⟨q,d,hq,low,hd,prim,E',phaseOne prim P⟩

end ShadowOrientedNarrowCycleCorridor
