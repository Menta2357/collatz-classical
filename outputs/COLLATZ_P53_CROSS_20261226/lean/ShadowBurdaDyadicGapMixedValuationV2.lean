import ShadowBurdaDyadicGapMixedGrowthV2
namespace ShadowBurdaDyadicGapMixedValuationV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M L start finish)
set_option maxHeartbeats 5000000
def center (p : Nat) : Nat := 3299*p+70366
theorem centerStep (v : Nat) : M*center (finish v)=L*center (start v) := by
  unfold center start finish M L
  omega
private theorem cancelOdd (k a b : Nat) (odd : a%2=1) (H : 2^k∣a*b) : 2^k∣b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,E⟩ := H
    rw [Nat.pow_succ,show 2^k*2*v=2*(2^k*v) by ac_rfl] at E
    have H2 : (a*b)%2=0 := by rw [E]; omega
    rw [Nat.mul_mod,odd] at H2
    have be : b%2=0 := by simpa using H2
    let c:=b/2
    have B : b=2*c := by dsimp [c]; omega
    rw [B,show a*(2*c)=2*(a*c) by ac_rfl] at E
    have Ec := Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:Nat)) E
    obtain ⟨s,S⟩ := ih c ⟨v,Ec⟩
    refine ⟨s,?_⟩
    rw [B,S,Nat.pow_succ]; ac_rfl
private theorem oddL (n : Nat) : L^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]; rfl
theorem book (p n : Nat)
    (H : ∀ j, j<n → orbit p (14*j)%M=14838) :
    M^n*center (orbit p (14*n))=L^n*center p := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have I := ih (fun j hj => H j (by omega))
    let q:=orbit p (14*n)
    let v:=q/M
    have E : q=start v := by
      have R := Nat.mod_add_div q M
      have B := H n (by omega)
      change q%M=14838 at B
      rw [B] at R
      unfold start v
      omega
    have X := (ShadowBurdaDyadicGapMixedGrowthV2.step v).1
    have S : orbit p (14*(n+1))=finish v := by
      rw [show 14*(n+1)=14*n+14 by omega,orbit_add]
      change orbit q 14=finish v
      rw [E,X]
    calc
      M^(n+1)*center (orbit p (14*(n+1))) = M^n*(M*center (finish v)) := by rw [S,Nat.pow_succ,Nat.mul_assoc]
      _=M^n*(L*center (start v)) := by rw [centerStep]
      _=L*(M^n*center q) := by rw [E]; ac_rfl
      _=L^(n+1)*center p := by rw [show M^n*center q=L^n*center p from I,Nat.pow_succ]; ac_rfl
theorem divisibility (p n : Nat)
    (H : ∀ j, j<n → orbit p (14*j)%M=14838) : 2^(14*n)∣center p := by
  have E := book p n H
  have V : M^n=2^(14*n) := by unfold M; rw [Nat.pow_mul]
  rw [V] at E
  exact cancelOdd (14*n) (L^n) (center p) (oddL n) ⟨center (orbit p (14*n)),E.symm⟩
theorem bound (p n : Nat)
    (H : ∀ j, j<n → orbit p (14*j)%M=14838) : 2^(14*n)≤center p :=
  Nat.le_of_dvd (by unfold center; omega) (divisibility p n H)
end ShadowBurdaDyadicGapMixedValuationV2
