import ShadowOrientedHeightLadder
namespace ShadowOrientedHeightRun
set_option maxHeartbeats 1500000

theorem cancelOdd {p : Nat} (odd : p%2=1) (k x : Nat) :
    2^k ∣ p*x → 2^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    intro H
    obtain ⟨z,eq⟩ := H
    have H2 : p*x%2=0 := by
      rw [eq,Nat.pow_succ,show 2^k*2*z=2*(2^k*z) by ac_rfl]
      omega
    rw [Nat.mul_mod,odd, Nat.one_mul] at H2
    let y := x/2
    have Y : x=2*y := by unfold y; omega
    have E : p*y=2^k*z := by
      rw [Y,Nat.pow_succ,show p*(2*y)=2*(p*y) by ac_rfl,
        show 2^k*2*z=2*(2^k*z) by ac_rfl] at eq
      omega
    obtain ⟨q,hq⟩ := ih y ⟨z,E⟩
    refine ⟨q,?_⟩
    rw [Y,hq,Nat.pow_succ]
    ac_rfl

/-- Linear exact invariant of a frozen high-rung type. -/
theorem identity {e g c d : Nat} (eq : 2^e*d=(2^e+g)*c+1) :
    2^e*(g*d+1)=(2^e+g)*(g*c+1) := by
  calc
    _ = g*(2^e*d)+2^e := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    _ = _ := by
      rw [eq,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
      ac_rfl

theorem payBits {e g c d k : Nat} (odd : (2^e+g)%2=1)
    (eq : 2^e*d=(2^e+g)*c+1)
    (hd : 2^k ∣ g*d+1) :
    2^(e+k) ∣ g*c+1 := by
  obtain ⟨z,eqz⟩ := hd
  apply cancelOdd odd
  refine ⟨z,?_⟩
  rw [← identity eq, eqz,Nat.pow_add,Nat.mul_assoc]

def Run (e g : Nat) : Nat → Nat → Nat → Prop
  | 0,c,d => c=d
  | k+1,c,d => ∃ v, 2^e*v=(2^e+g)*c+1 ∧ Run e g k v d

theorem bits {e g : Nat} (odd : (2^e+g)%2=1) :
    ∀ k c d, Run e g k c d → 2^(e*k) ∣ g*c+1 := by
  intro k
  induction k with
  | zero => intro c d h; simp
  | succ k ih =>
    intro c d h
    obtain ⟨v,eq,rest⟩ := h
    have H := payBits odd eq (ih v d rest)
    rw [Nat.mul_succ,Nat.add_comm]
    exact H

theorem bounded {e g k c d : Nat} (odd : (2^e+g)%2=1)
    (h : Run e g k c d) :
    e*k ≤ (g*c+1).log2 := by
  apply (Nat.le_log2 (by omega : g*c+1≠0)).2
  exact Nat.le_of_dvd (by omega) (bits odd k c d h)

theorem noInfinite {e g : Nat} (ep : 0<e) (odd : (2^e+g)%2=1)
    (c : Nat) :
    ¬∀ k, ∃ d, Run e g k c d := by
  intro H
  obtain ⟨d,r⟩ := H ((g*c+1).log2+1)
  have L := bounded odd r
  have E := Nat.mul_le_mul_right ((g*c+1).log2+1) ep
  omega
end ShadowOrientedHeightRun
