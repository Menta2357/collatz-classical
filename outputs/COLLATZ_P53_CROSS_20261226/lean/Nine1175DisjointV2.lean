import Nine1175BridgeV2

namespace Nine1175Table
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

theorem uniqueOddFour (h j b c : Nat) (eq : 4^h*b=4^j*c)
    (ob : b%2=1) (oc : c%2=1) : h=j ∧ b=c := by
  induction h generalizing j with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    cases j with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq; omega
    | succ j =>
      rw [Nat.pow_succ,Nat.mul_assoc,
        show 4^j*(4*c)=4*(4^j*c) by ac_rfl] at eq
      omega
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,
      show 4^h*(4*b)=4*(4^h*b) by ac_rfl] at eq
    cases j with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq; omega
    | succ j =>
      rw [Nat.pow_succ,Nat.mul_assoc,
        show 4^j*(4*c)=4*(4^j*c) by ac_rfl] at eq
      have z := ih j (by omega)
      omega

def New (k : Nat) : Prop := ∃ h b, 9≤h ∧
  3*Nine1175Fast.q k+1=2*(1+4^h*b) ∧ Phase ((3^h*b)%256)

def Old37 (k : Nat) : Prop := ∃ h b, 9≤h ∧
  3*Nine1175Fast.q k+1=2*(1+4^h*b) ∧ (3^h*b)%256=37

theorem phaseNot37 (r : Nat) (hr : Phase r) : r≠37 := by
  unfold Phase at hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r <;> decide

theorem disjoint37 (k : Nat) : New k → ¬Old37 k := by
  rintro ⟨h,b,hh,eq,phase⟩ ⟨j,c,hj,eqj,phasej⟩
  have ob : b%2=1 := by
    have pm : (3^h*b)%2=1 := by
      have p := phaseOdd ((3^h*b)%256) phase
      omega
    by_cases z : b%2=1
    · exact z
    · have be : b%2=0 := by omega
      have e : b=2*(b/2) := by omega
      rw [e,show 3^h*(2*(b/2))=2*(3^h*(b/2)) by ac_rfl] at pm
      omega
  have oc : c%2=1 := Nine1175Fast.oddCofactor j c phasej
  have pe : 4^h*b=4^j*c := by omega
  obtain ⟨he,be⟩ := uniqueOddFour h j b c pe ob oc
  subst j
  subst c
  exact phaseNot37 ((3^h*b)%256) phase phasej

theorem freshH8 (k : Nat) (g : New k) (t : Nat) : k≠Nine1175H8.k t := by
  obtain ⟨h,b,hh,eq,_⟩ := g
  exact Nine1175Fast.outsideH8 k h b hh eq t

end Nine1175Table
