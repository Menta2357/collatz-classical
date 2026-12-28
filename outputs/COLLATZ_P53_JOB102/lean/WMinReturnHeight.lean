import WMinReturn911Bridge
namespace WMinReturnHeight
open WMinReturn911
theorem iterAdd (k l n : Nat) : iter (k+l) n=iter l (iter k n) := by
  induction k generalizing n with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_add]
    change iter (k+l) (F n)=iter l (iter k (F n))
    exact ih (F n)
theorem oddStep (n : Nat) (P : 0<n) : F (2*n-1)=3*n-1 := by
  unfold F
  have E : (2*n-1)%2≠0 := by omega
  rw [if_neg E]
  omega
theorem oddRun (k v : Nat) (V : 0<v) : iter k (2^k*v-1)=3^k*v-1 := by
  induction k generalizing v with
  | zero => simp [iter]
  | succ k ih =>
    have P : 0<2^k*v := Nat.mul_pos (Nat.pow_pos (by decide)) V
    have H : 2^(k+1)*v=2*(2^k*v) := by rw [Nat.pow_succ]; ac_rfl
    have H2 : 3*(2^k*v)=2^k*(3*v) := by ac_rfl
    rw [H]
    change iter k (F (2*(2^k*v)-1))=3^(k+1)*v-1
    rw [oddStep _ P,H2,ih (3*v) (by omega)]
    rw [Nat.pow_succ,Nat.mul_assoc]
theorem localPair (a : Nat) (P : 0<a) (H : a%4=3) :
    iter 2 (a-1)=iter 2 (3*a-1) := by
  have E1 : F (a-1)=(a-1)/2 := by
    unfold F
    rw [if_pos (by omega)]
  have E2 : F (3*a-1)=(3*a-1)/2 := by
    unfold F
    rw [if_pos (by omega)]
  have O1 : ((a-1)/2)%2≠0 := by omega
  have O2 : ((3*a-1)/2)%2=0 := by omega
  change F (F (a-1))=F (F (3*a-1))
  rw [E1,E2]
  unfold F
  rw [if_neg O1,if_pos O2]
  omega
theorem meetHeight (h v : Nat) (V : 0<v) (H : (3^(h+4)*v)%4=3) :
    iter (h+5) (24*(2^h*v)-1)=iter (h+7) (32*(2^h*v)-1) := by
  have P : 24*(2^h*v)=2^(h+3)*(3*v) := by
    rw [Nat.pow_add,show (2:Nat)^3=8 by decide]
    change (8*3)*(2^h*v)= (2^h*8)*(3*v)
    ac_rfl
  have Q : 32*(2^h*v)=2^(h+5)*v := by
    rw [Nat.pow_add,show (2:Nat)^5=32 by decide]
    ac_rfl
  have A : 0<3^(h+4)*v := Nat.mul_pos (Nat.pow_pos (by decide)) V
  have P2 : 3^(h+3)*(3*v)=3^(h+4)*v := by
    calc
      3^(h+3)*(3*v) = (3^(h+3)*3)*v := by ac_rfl
      _ = 3^(h+4)*v := rfl
  have Q2 : 3^(h+5)*v=3*(3^(h+4)*v) := by
    calc
      3^(h+5)*v = (3^(h+4)*3)*v := rfl
      _ = 3*(3^(h+4)*v) := by ac_rfl
  rw [P,Q]
  change iter ((h+3)+2) (2^(h+3)*(3*v)-1)=iter ((h+5)+2) (2^(h+5)*v-1)
  rw [iterAdd (h+3) 2,iterAdd (h+5) 2,oddRun _ _ (by omega),oddRun _ _ V,P2,Q2]
  exact localPair _ A H
theorem highHeight (C : Nat → Prop) (inv : ∀ n, C (F n) ↔ C n)
    (s h v : Nat) (V : 0<v) (H : (3^(h+4)*v)%4=3)
    (B : 35*(32*(2^h*v))≤s)
    (region : ∀ n, 0<n → 81*(n+1)≤2*s → C n) :
    C (32*(2^h*v)-1) := by
  have A : 0<2^h*v := Nat.mul_pos (Nat.pow_pos (by decide)) V
  have P := budget _ _ A B
  have G := region _ P.1 P.2
  have J := (WMinReturn911Bridge.iterC C inv (h+5) _).mpr G
  rw [meetHeight h v V H] at J
  exact (WMinReturn911Bridge.iterC C inv (h+7) _).mp J
end WMinReturnHeight
