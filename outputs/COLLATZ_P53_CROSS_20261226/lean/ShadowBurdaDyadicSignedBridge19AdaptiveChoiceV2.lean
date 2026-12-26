import ShadowBurdaDyadicSignedBridge19AdaptivePayV3
namespace ShadowBurdaDyadicSignedBridge19AdaptiveChoiceV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicSignedOddRunUniformV2 ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
set_option maxHeartbeats 1000000
def L (n k : Nat) := (19+k)+(n-1)
def H (k : Nat) := 2*(19+k)
def C (n : Nat) := 2^(n-1)+1
private theorem odd3 (h : Nat) : 3^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
theorem chooseD (k : Nat) : ∃ d0 : Nat, d0<2097152 ∧ (3^(11+k)*d0)%2097152=2079341 ∧ d0%2=1 := by
  obtain ⟨d0,lt,E⟩ := DyadicSelector.existsAffine 0 (3^(11+k)) 2079341 21 (odd3 _)
  have E' : (3^(11+k)*d0)%2097152=2079341 := by simpa using E
  have P := Nat.mod_mod_of_dvd (3^(11+k)*d0) (by decide : 2∣2097152)
  rw [E',Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at P
  exact ⟨d0,lt,E',by omega⟩
theorem choose (n k : Nat) (_N : n=6 ∨ n=7) :
    ∃ d0 b0 : Nat, d0<2097152 ∧ d0%2=1 ∧
      (3^(11+k)*d0)%2097152=2079341 ∧ b0<2^(L n k+21) ∧
      (3^(H k)*b0)%2^(L n k+21)=2^(L n k)*d0-C n := by
  obtain ⟨d0,dl,F,D⟩ := chooseD k
  have P : 2^(L n k)*d0<2^(L n k+21) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left dl (Nat.pow_pos (by decide))
  obtain ⟨b0,bl,E⟩ := DyadicSelector.existsAffine 0 (3^(H k)) (2^(L n k)*d0-C n) (L n k+21) (odd3 _)
  have E' : (3^(H k)*b0)%2^(L n k+21)=2^(L n k)*d0-C n := by
    rw [Nat.zero_add] at E
    exact E.trans (Nat.mod_eq_of_lt (by omega))
  exact ⟨d0,b0,dl,D,F,bl,E'⟩
theorem normalize (n k d0 b : Nat) (N : n=6 ∨ n=7) (D : d0%2=1)
    (F : (3^(11+k)*d0)%2097152=2079341)
    (B : (3^(H k)*b)%2^(L n k+21)=2^(L n k)*d0-C n) :
    ∃ d : Nat, 0<d ∧ d%2=1 ∧
      3^(H k)*b+1=2^(n-1)*c (19+k) d ∧
      (3^(11+k)*d)%2097152=2079341 ∧ b%2=1 := by
  have S : C n≤2^(L n k)*d0 := by
    have Q : 2^(n-1+1)≤2^(L n k) := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by unfold L; omega)
    have R := Nat.mul_le_mul_right d0 Q
    have J : 0<d0 := by omega
    rcases N with rfl|rfl
    · change 64*d0≤2^(L 6 k)*d0 at R
      change 33≤2^(L 6 k)*d0
      omega
    · change 128*d0≤2^(L 7 k)*d0 at R
      change 65≤2^(L 7 k)*d0
      omega
  let z:=3^(H k)*b/2^(L n k+21)
  let d:=d0+2097152*z
  have A := Nat.mod_add_div (3^(H k)*b) (2^(L n k+21))
  rw [B,Nat.pow_add] at A
  change 2^(L n k)*d0-C n+2^(L n k)*2097152*(3^(H k)*b/(2^(L n k)*2097152))=3^(H k)*b at A
  have A' : 2^(L n k)*d0-C n+2^(L n k)*2097152*z=3^(H k)*b := by simpa only [z,Nat.pow_add] using A
  have Q : 2^(L n k)*d=3^(H k)*b+C n := by
    unfold d
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega
  have O : d%2=1 := by unfold d; omega
  have Q' : 2^(n-1)*(2^(19+k)*d)=3^(H k)*b+C n := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show n-1+(19+k)=L n k by unfold L; omega]
    exact Q
  have P : 0<2^(19+k)*d := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have U : 3^(H k)*b+1=2^(n-1)*c (19+k) d := by
    unfold c
    rcases N with rfl|rfl
    · change 32*(2^(19+k)*d)=3^(H k)*b+33 at Q'
      change 3^(H k)*b+1=32*(2^(19+k)*d-1)
      omega
    · change 64*(2^(19+k)*d)=3^(H k)*b+65 at Q'
      change 3^(H k)*b+1=64*(2^(19+k)*d-1)
      omega
  have J : (3^(11+k)*d)%2097152=2079341 := by
    unfold d
    rw [Nat.mul_add,show 3^(11+k)*(2097152*z)=2097152*(3^(11+k)*z) by ac_rfl,Nat.add_mul_mod_self_left]
    exact F
  have bb : b%2=1 := by
    have p : 0<L n k := by unfold L; omega
    have t : 2∣2^(L n k) := by
      obtain ⟨l,e⟩ : ∃ l,L n k=l+1 := ⟨L n k-1,by omega⟩
      rw [e,Nat.pow_succ]
      exact ⟨2^l,Nat.mul_comm _ _⟩
    have he := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans t (Nat.dvd_mul_right _ d))
    rw [Q,Nat.add_mod,Nat.mul_mod,odd3,Nat.one_mul,Nat.mod_mod] at he
    rcases N with rfl|rfl <;> change (b%2+1)%2=0 at he <;> omega
  exact ⟨d,by omega,O,U,J,bb⟩
end ShadowBurdaDyadicSignedBridge19AdaptiveChoiceV2
