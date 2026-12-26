import ShadowBurdaDyadicGapWord
namespace ShadowBurdaDyadicGapWordBookV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaDyadicGapMixedGrowthV2 (M L)
open ShadowBurdaDyadicGapWord (res fin cost Follows)
set_option maxHeartbeats 5000000
def intercept : List Bool → Nat
 | [] => 0
 | a::w => L^w.length*cost a+M*intercept w
def D (w : List Bool) := M^w.length
def N (w : List Bool) := L^w.length
def Δ (w : List Bool) := N w-D w
def centerW (w : List Bool) (p : Nat) := Δ w*p+intercept w
theorem bookStep (a : Bool) (p : Nat) (H : p%M=res a) :
    M*orbit p 14=L*p+cost a := by
  let v:=p/M
  have E := Nat.mod_add_div p M
  rw [H] at E
  have P : p=res a+M*v := E.symm
  have S := (ShadowBurdaDyadicGapWord.step a v).1
  rw [←P] at S
  rw [S,P]
  cases a
  · change 16384*(17830+19683*v)=19683*(14838+16384*v)+70366
    omega
  · change 16384*(3068+19683*v)=19683*(2550+16384*v)+74462
    omega
theorem book (w : List Bool) (p : Nat) (H : Follows p w) :
    D w*orbit p (14*w.length)=N w*p+intercept w := by
  induction w generalizing p with
  | nil => simp [D,N,intercept,orbit]
  | cons a w ih =>
    have H' : p%M=res a ∧ Follows (orbit p 14) w := H
    have I := ih (orbit p 14) H'.2
    have S := bookStep a p H'.1
    have E : 14*(a::w).length=14+14*w.length := by simp; omega
    rw [E,orbit_add]
    unfold D N at *
    simp only [List.length_cons,intercept]
    rw [Nat.pow_succ,Nat.pow_succ,show M^w.length*M=M*M^w.length by ac_rfl,Nat.mul_assoc,I,
      Nat.mul_add,show M*(L^w.length*orbit p 14)=L^w.length*(M*orbit p 14) by ac_rfl,S,Nat.mul_add]
    ac_rfl
private theorem delta (w : List Bool) : Δ w+D w=N w := by
  have H : D w≤N w := by unfold D N; exact Nat.pow_le_pow_left (by decide) _
  unfold Δ
  omega
theorem centerStep (w : List Bool) (p : Nat) (H : Follows p w) :
    D w*centerW w (orbit p (14*w.length))=N w*centerW w p := by
  have Q := book w p H
  have E := delta w
  unfold centerW
  calc
    D w*(Δ w*orbit p (14*w.length)+intercept w)=
      Δ w*(D w*orbit p (14*w.length))+D w*intercept w := by rw [Nat.mul_add]; ac_rfl
    _=Δ w*(N w*p+intercept w)+D w*intercept w := by rw [Q]
    _=N w*(Δ w*p)+(Δ w+D w)*intercept w := by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
    _=N w*(Δ w*p+intercept w) := by rw [E,Nat.mul_add]
private theorem centerPos (w : List Bool) (p : Nat) (W : w≠[]) : 0<centerW w p := by
  cases w with
  | nil => contradiction
  | cons a w =>
    have E : 0<L^w.length*cost a := Nat.mul_pos (Nat.pow_pos (by decide)) (by cases a <;> decide)
    unfold centerW intercept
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
theorem repeatBook (w : List Bool) (p n : Nat)
    (H : ∀ j, j<n → Follows (orbit p ((14*w.length)*j)) w) :
    D w^n*centerW w (orbit p ((14*w.length)*n))=N w^n*centerW w p := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have I := ih (fun j hj => H j (by omega))
    let q:=orbit p ((14*w.length)*n)
    have S := centerStep w q (H n (by omega))
    have R : orbit p ((14*w.length)*(n+1))=orbit q (14*w.length) := by
      rw [Nat.mul_succ,orbit_add]
    calc
      D w^(n+1)*centerW w (orbit p ((14*w.length)*(n+1))) =
        D w^n*(D w*centerW w (orbit q (14*w.length))) := by rw [R,Nat.pow_succ,Nat.mul_assoc]
      _=D w^n*(N w*centerW w q) := by rw [S]
      _=N w*(D w^n*centerW w q) := by ac_rfl
      _=N w^(n+1)*centerW w p := by rw [show D w^n*centerW w q=N w^n*centerW w p from I,Nat.pow_succ]; ac_rfl
theorem periodicBound (w : List Bool) (p n : Nat) (W : w≠[])
    (H : ∀ j, j<n → Follows (orbit p ((14*w.length)*j)) w) :
    2^((14*w.length)*n)≤centerW w p := by
  have E := repeatBook w p n H
  have V : D w^n=2^((14*w.length)*n) := by unfold D M; rw [Nat.pow_mul,Nat.pow_mul]
  have O : N w^n%2=1 := by unfold N; rw [←Nat.pow_mul]; exact oddL _
  rw [V] at E
  have B := cancelOdd ((14*w.length)*n) (N w^n) (centerW w p) O
    ⟨centerW w (orbit p ((14*w.length)*n)),E.symm⟩
  exact Nat.le_of_dvd (centerPos w p W) B
end ShadowBurdaDyadicGapWordBookV2
