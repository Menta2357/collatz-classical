import B8ExactBalance

namespace CollatzCharacterBridge.B8ExactBalanceRecord

open StagedCylinder (Segment compose)
open B8ExactBalance (charge chargeCompose covers covers_iff_charge episodeCharge)
open A2LongDoseStrictReentry (localCost)

private theorem episodeBound (r q : Nat) :
    charge (r+q+1) (r+2*q+1) (3*localCost r q+2^(r+2*q)) < 3*2^(r+2*q+1) := by
  rw [episodeCharge,Nat.pow_succ 2 (r+2*q),Nat.pow_add 2 r (2*q),Nat.pow_mul 2 2 q]
  change 6*(2^r*(4^q-3^q)) < 3*((2^r*4^q)*2)
  have cut : 4^q-3^q<4^q :=
    Nat.sub_lt (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    _ < 6*(2^r*4^q) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left cut (Nat.pow_pos (by decide))) (by decide)
    _ = _ := by
      change (3*2)*(2^r*4^q) = 3*((2^r*4^q)*2)
      ac_rfl

/-- Each suffix after an episode has multiplicative factor at most one.
These are exactly the comparisons of the final product with the nonempty
prefixes. The overall margin also implies that the empty prefix wins. -/
inductive RecordTail : Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | empty (Y : Nat) : RecordTail 0 Y Y 0 0 0
  | prepend {m Y X Q r q l R E : Nat}
      (ep : Segment Y X (r+q+1) (r+2*q+1) (3*localCost r q+2^(r+2*q)))
      (rest : RecordTail m X Q l R E) (suffixRatio : 3^l≤2^R) :
      RecordTail (m+1) Y Q (r+q+1+l) (r+2*q+1+R)
        (3^l*(3*localCost r q+2^(r+2*q))+2^(r+2*q+1)*E)

theorem record_bound {m Y Q k S C : Nat} (chain : RecordTail m Y Q k S C) :
    Segment Y Q k S C ∧ charge k S C≤3*m*2^S ∧
    (0<m → charge k S C<3*m*2^S) := by
  induction chain with
  | empty Y =>
    exact ⟨⟨A2Header.Physical.refl Y,by simp⟩,by simp [charge],by omega⟩
  | @prepend m Y X Q r q l R E ep rest ratio ih =>
    obtain ⟨later,laterDebt,_⟩ := ih
    have epDebt := episodeBound r q
    have discounted :
        3^l*charge (r+q+1) (r+2*q+1) (3*localCost r q+2^(r+2*q))
          < 2^R*(3*2^(r+2*q+1)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ratio)
        (Nat.mul_lt_mul_of_pos_left epDebt (Nat.pow_pos (by decide)))
    have bound :
        charge (r+q+1+l) (r+2*q+1+R)
          (3^l*(3*localCost r q+2^(r+2*q))+2^(r+2*q+1)*E)
          < 3*(m+1)*2^(r+2*q+1+R) := by
      rw [chargeCompose ep later]
      calc
        _ < 2^R*(3*2^(r+2*q+1))+2^(r+2*q+1)*(3*m*2^R) :=
          Nat.add_lt_add_of_lt_of_le discounted (Nat.mul_le_mul_left _ laterDebt)
        _ = _ := by
          simp only [Nat.pow_add 2 (r+2*q+1) R,Nat.mul_add,Nat.add_mul,Nat.mul_one]
          ac_rfl
    exact ⟨compose ep later,Nat.le_of_lt bound,fun _ => bound⟩

/-- Nexo's coarse sufficient margin implies the exact physical test. -/
theorem record_repayment {m Y Q k S C : Nat} (chain : RecordTail m Y Q k S C)
    (live : 0<m) (margin : 3^k*(Y+1)+3*m*2^S≤2^S*(Y+1)) :
    Segment Y Q k S C ∧ covers Y k S C := by
  obtain ⟨tail,_,strict⟩ := record_bound chain
  exact ⟨tail,(covers_iff_charge tail).mpr
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (strict live) _) margin)⟩

end CollatzCharacterBridge.B8ExactBalanceRecord
