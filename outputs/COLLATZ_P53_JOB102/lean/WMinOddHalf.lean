import WMinReturnHeight
namespace WMinOddHalf
open WMinReturn911 WMinReturnHeight
theorem meetHalf (h v : Nat) (V : 0<v) (H : (3^h*v)%4=3) :
    iter (h+2) (2^h*v-1)=iter (h+3) (2^(h+1)*v-1) := by
  have P : 0<3^h*v := Nat.mul_pos (Nat.pow_pos (by decide)) V
  have E : 3^(h+1)*v=3*(3^h*v) := by
    calc
      3^(h+1)*v = (3^h*3)*v := rfl
      _ = 3*(3^h*v) := by ac_rfl
  change iter (h+2) (2^h*v-1)=iter ((h+1)+2) (2^(h+1)*v-1)
  rw [iterAdd h 2,iterAdd (h+1) 2,oddRun _ _ V,oddRun _ _ V,E]
  exact localPair _ P H
theorem halfRegion (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n)
    (s h v : Nat) (V : 0<v) (P : 1<2^h*v) (H : (3^h*v)%4=3)
    (B : 81*(2^h*v)≤2*s)
    (region : ∀ n, 0<n → 81*(n+1)≤2*s → C n) :
    C (2^(h+1)*v-1) := by
  have G := region (2^h*v-1) (by omega) (by omega)
  have J := (WMinReturn911Bridge.iterC C inv (h+2) _).mpr G
  rw [meetHalf h v V H] at J
  exact (WMinReturn911Bridge.iterC C inv (h+3) _).mp J
theorem ternaryFreeHalfSelector (n : Nat) (N : 1<n) (_O : n%2=1)
    (h v : Nat) (D : n+1=2^(h+1)*v) (V : 0<v)
    (H : (3^h*v)%4=3) (s : Nat) (B : 81*(n+1)≤4*s)
    (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n)
    (region : ∀ n, 0<n → 81*(n+1)≤2*s → C n) :
    C n := by
  have E : 2^(h+1)*v=2*(2^h*v) := by rw [Nat.pow_succ]; ac_rfl
  have P : 1<2^h*v := by omega
  have Q : 81*(2^h*v)≤2*s := by omega
  have G := halfRegion C inv s h v V P H Q region
  have Eq : 2^(h+1)*v-1=n := by omega
  rwa [Eq] at G
end WMinOddHalf
