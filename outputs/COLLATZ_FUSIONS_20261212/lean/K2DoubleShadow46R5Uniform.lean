import K2DoubleShadow46R5Next

namespace K2DoubleShadow46R5Uniform

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open K2DoubleShadow46R5Complement (a u)
open K2DoubleShadow46R5Next (target indices auxiliaries pathX pathP pathV pathY)

/-- The four books apply at every offset j = h - 2. -/
theorem transferOfSmaller (h : Nat) (atLeastTwo : 2 ≤ h)
    (smaller : ∀ i, i < u h → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u h) := by
  let j := h-2
  have offset : 2+j=h := by dsimp [j]; omega
  have ident : target j=u h := by unfold target; rw [offset]
  rw [← ident] at smaller ⊢
  intro hx
  obtain ⟨_,_,pLt,vLt⟩ := indices j
  obtain ⟨pRank,pEligible,vRank,vEligible⟩ := auxiliaries j
  have hp := (converges_shift _ 4).mpr hx
  rw [(pathX j).1] at hp
  have meet := (converges_shift _ 10).mpr (smaller _ pLt pRank pEligible hp)
  rw [(pathP j).1, ← (pathV j).1] at meet
  have hv := smaller _ vLt vRank vEligible ((converges_shift _ 6).mp meet)
  apply (converges_shift _ 8).mp
  rw [(pathY j).1]
  exact hv

/-- D12 supplies h = 0, and the certified phase 245 supplies h = 1. -/
theorem transferAtOfSmaller (h : Nat)
    (smaller : ∀ i, i < u h → LowRank i → Eligible0 i → Transfer i) :
    Transfer (u h) := by
  by_cases atLeastTwo : 2 ≤ h
  · exact transferOfSmaller h atLeastTwo smaller
  have small : h=0 ∨ h=1 := by omega
  rcases small with rfl | rfl
  · have ident : u 0=K2D12LowResidual.u 0 := (K2D12LowResidual.u_value 0).symm
    rw [ident] at smaller ⊢
    exact K2D12LowResidual.transfer_of_smaller_base0 0 smaller
  · exact K2DoubleShadow46R5Complement.transferOfSmaller 0 smaller

theorem transferAt (base : LowResidual0) (h : Nat) : Transfer (u h) :=
  transferAtOfSmaller h (fun i _ => base i)

/-- The complete physically activated r = 5 domain, with the original index. -/
theorem transferOfEntry (base : LowResidual0) (j w : Nat)
    (entry : K2DoubleShadow46.x j+1=2^5*w) (odd : w%2=1) :
    Transfer (Base65K2.originalIndex (K2DoubleShadow46.t j)) := by
  obtain ⟨h, rfl, _⟩ := (K2DoubleShadow46R5Complement.exactR5 j w).mp ⟨entry, odd⟩
  rw [← (K2DoubleShadow46R5Complement.original h).2.1]
  exact transferAt base h

theorem transferOfParameter (base : LowResidual0) (t : Nat)
    (phase : t%4096=1245) : Transfer (Base65K2.originalIndex t) := by
  obtain ⟨ht, ident, _⟩ := K2DoubleShadow46R5Complement.original (t/4096)
  have eq : t=K2DoubleShadow46.t (a (t/4096)) := by omega
  rw [eq, ← ident]
  exact transferAt base (t/4096)

end K2DoubleShadow46R5Uniform
