import MinYRecCommonNoShort
namespace MinYRecCommonCRT
private theorem solve (A D r k : Nat) (odd : D%2=1) :
    ∃ x v : Nat, A+D*x=r+2^k*v := by
  induction k with
  | zero =>
    have hd : 1*r ≤ D*r := Nat.mul_le_mul_right r (by omega)
    exact ⟨r,A+D*r-r,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
  | succ k ih =>
    obtain ⟨x,v,hv⟩:=ih
    rw [Nat.pow_succ]
    by_cases he : v%2=0
    · refine ⟨x,v/2,?_⟩
      rw [Nat.mul_assoc,show 2*(v/2)=v by omega]
      exact hv
    · refine ⟨x+2^k,(v+D)/2,?_⟩
      rw [Nat.mul_add,←Nat.add_assoc,hv,Nat.mul_assoc,
        show 2*((v+D)/2)=v+D by omega,Nat.mul_add,Nat.add_assoc,
        Nat.mul_comm D (2^k)]
private theorem raise (h : Nat) : 2^(2*h+3)=4^h*8 := by
  rw [Nat.pow_add,Nat.pow_mul]
private theorem three (h : Nat) : 3^h%8=1 ∨ 3^h%8=3 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with A|A <;> rw [A] <;> decide
def c (h : Nat) := if 3^h%8=1 then 3 else 1
theorem cpos (h : Nat) : 0<c h := by unfold c; split <;> decide
theorem cmod (h : Nat) : (3^h*c h)%8=3 := by
  unfold c
  rw [Nat.mul_mod]
  rcases three h with A|A <;> rw [A] <;> decide
theorem pFamily (h r : Nat) : ∃ p v : Nat,
    p%27=r%27 ∧ 0<v ∧ 27+81*p=4^h*v ∧ (3^h*v)%8=3 := by
  obtain ⟨x,q,Q⟩ := solve (27+81*r) (81*27) (4^h*c h) (2*h+3) (by decide)
  refine ⟨r+27*x,c h+8*q,by omega,by have := cpos h; omega,?_,?_⟩
  · rw [raise] at Q
    rw [Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc,Q,Nat.mul_add,Nat.mul_assoc]
  · have H : (c h+8*q)%8=c h%8 := by omega
    rw [Nat.mul_mod,H,←Nat.mul_mod]
    exact cmod h
theorem sFamily (h r : Nat) (R : r=11 ∨ r=20) :
    ∃ p k v : Nat, p%27=r ∧ 0<v ∧ 27+81*p=4^h*v ∧ (3^h*v)%8=3 ∧
      8+9*k=2*(49+64*(2+8*p)) ∧ (113+128*k)%3=(if r=11 then 2 else 1) := by
  obtain ⟨p,v,P,V,N,H⟩:=pFamily h r
  have E : p%27=r := by rcases R with rfl|rfl <;> omega
  let k := (346+1024*p)/9
  have K : 8+9*k=2*(49+64*(2+8*p)) := by
    rcases R with rfl|rfl <;> dsimp [k] <;> omega
  refine ⟨p,k,v,E,V,N,H,K,?_⟩
  rcases R with rfl|rfl <;> dsimp [k] <;> omega

theorem shiftFamily (h p k v z : Nat)
    (N : 27+81*p=4^h*v) (H : (3^h*v)%8=3)
    (E : 8+9*k=2*(49+64*(2+8*p))) :
    let M := 2^(2*h+3)
    let p' := p+27*M*z
    let k' := k+3072*M*z
    let v' := v+17496*z
    27+81*p'=4^h*v' ∧ (3^h*v')%8=3 ∧
      8+9*k'=2*(49+64*(2+8*p')) := by
  dsimp only
  constructor
  · rw [raise]
    calc
      27+81*(p+27*(4^h*8)*z) =
          27+81*p+4^h*(17496*z) := by
        have F : 81*(27*(4^h*8)*z)=4^h*(17496*z) := by
          calc
            _ = (81*27*8)*(4^h*z) := by ac_rfl
            _ = 17496*(4^h*z) := rfl
            _ = _ := by ac_rfl
        rw [Nat.mul_add,←Nat.add_assoc,F]
      _ = 4^h*(v+17496*z) := by rw [N,Nat.mul_add]
  constructor
  · have A : (v+17496*z)%8=v%8 := by omega
    rw [Nat.mul_mod, A, ←Nat.mul_mod]
    exact H
  · simp only [Nat.mul_add,Nat.mul_assoc] at E ⊢
    omega
def J := 4447950888315389713045879700064215938
def JD := 5474401089420219382077155933569751763
theorem factor (h : Nat) : 2^(2*h+20)=131072*2^(2*h+3) := by
  rw [show 2*h+20=17+(2*h+3) by omega,Nat.pow_add]
theorem ingress1021 (h : Nat) :
    ∃ t₀ : Nat, ∀ w : Nat, ∃ p k v : Nat,
      J+JD*(t₀+2^(2*h+20)*w)=113+128*k ∧
      0<v ∧ 27+81*p=4^h*v ∧ (3^h*v)%8=3 ∧
      8+9*k=2*(49+64*(2+8*p)) := by
  obtain ⟨p,k,v,_,V,N,H,E,S⟩:=sFamily h 20 (.inr rfl)
  have S1 : (113+128*k)%3=1 := by exact S
  obtain ⟨t,q,Q⟩ := solve (J/3) (JD/3) ((113+128*k)/3) (2*h+20) (by decide)
  refine ⟨t,fun w => ?_⟩
  let z := q+(JD/3)*w
  obtain ⟨N',H',E'⟩ := shiftFamily h p k v z N H E
  refine ⟨p+27*2^(2*h+3)*z,k+3072*2^(2*h+3)*z,v+17496*z,?_,by omega,N',H',E'⟩
  have B : J+JD*t=113+128*k+3*(2^(2*h+20)*q) := by
    unfold J JD at Q ⊢
    omega
  have D : JD*(2^(2*h+20)*w)=3*(2^(2*h+20)*((JD/3)*w)) := by
    have d : JD=3*(JD/3) := by decide
    calc
      _ = (3*(JD/3))*(2^(2*h+20)*w) := congrArg (fun x=>x*(2^(2*h+20)*w)) d
      _ = _ := by ac_rfl
  calc
    _ = 113+128*k+3*(2^(2*h+20)*z) := by
      rw [Nat.mul_add,←Nat.add_assoc,B,D]
      dsimp only [z]
      simp only [Nat.mul_add,Nat.add_assoc]
    _ = _ := by
      have F : 3*(131072*2^(2*h+3)*z)=128*(3072*2^(2*h+3)*z) := by
        calc
          _ = (3*131072)*(2^(2*h+3)*z) := by ac_rfl
          _ = (128*3072)*(2^(2*h+3)*z) := rfl
          _ = _ := by ac_rfl
      rw [factor,F,Nat.mul_add 128 k, Nat.add_assoc]
end MinYRecCommonCRT
