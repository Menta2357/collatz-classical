import MinYRecCommonCRT
namespace MinYRecIngress167
open MinYRecCommonCRT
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
def A := 13294412207279755523446
def B := 26588814358957503287787
def D := 32768
def Z (u : Nat) := 675426114275250496+1350851717672992089*u
theorem factor (h : Nat) : 2^(2*h+35)=4294967296*2^(2*h+3) := by
  rw [show 2*h+35=32+(2*h+3) by omega,Nat.pow_add]
theorem ingress (h : Nat) :
    ∃ u₀ : Nat, ∀ w : Nat, ∃ p k v : Nat,
      A+B*(u₀+2^(2*h+35)*w)=D*(113+128*k) ∧
      0<v ∧ 27+81*p=4^h*v ∧ (3^h*v)%8=3 ∧
      8+9*k=2*(49+64*(2+8*p)) := by
  obtain ⟨p,k,v,_,V,N,H,E,S⟩:=sFamily h 11 (.inl rfl)
  have S2 : (113+128*k)%3=2 := S
  obtain ⟨u,q,Q⟩ := solve (A/3) (B/3) ((D*(113+128*k))/3) (2*h+35) (by decide)
  refine ⟨u,fun w => ?_⟩
  let z := q+(B/3)*w
  obtain ⟨N',H',E'⟩ := shiftFamily h p k v z N H E
  refine ⟨p+27*2^(2*h+3)*z,k+3072*2^(2*h+3)*z,v+17496*z,?_,by omega,N',H',E'⟩
  have B0 : A+B*u=D*(113+128*k)+3*(2^(2*h+35)*q) := by
    unfold A B D at Q ⊢
    omega
  have B1 : B*(2^(2*h+35)*w)=3*(2^(2*h+35)*((B/3)*w)) := by
    have d : B=3*(B/3) := by decide
    calc
      _ = (3*(B/3))*(2^(2*h+35)*w) := congrArg (fun x=>x*(2^(2*h+35)*w)) d
      _ = _ := by ac_rfl
  calc
    _ = D*(113+128*k)+3*(2^(2*h+35)*z) := by
      rw [Nat.mul_add,←Nat.add_assoc,B0,B1]
      dsimp only [z]
      simp only [Nat.mul_add,Nat.add_assoc]
    _ = _ := by
      have F : 3*(4294967296*2^(2*h+3)*z)=D*(128*(3072*2^(2*h+3)*z)) := by
        calc
          _ = (3*4294967296)*(2^(2*h+3)*z) := by ac_rfl
          _ = (D*128*3072)*(2^(2*h+3)*z) := rfl
          _ = _ := by ac_rfl
      rw [factor,F]
      simp only [Nat.mul_add,Nat.add_assoc]
private theorem frameMid (b s : Nat) (T : 81*b+29=256*s) : ∃ t,27*b=1+32*t ∧ 1+3*t=8*s := by
  have R : 27*b%32=1 := by omega
  refine ⟨27*b/32,by omega,by omega⟩

theorem frame (u s : Nat) (E : A+B*u=D*s) :
    ∃ b t : Nat, 243*Z u+86=128*b ∧ 27*b=1+32*t ∧ 1+3*t=8*s ∧ Z u%128=46 := by
  have Q : 81*(243*Z u+86)+3712=32768*s := by
    unfold A B D at E
    unfold Z
    omega
  let b := (243*Z u+86)/128
  have E1 : 243*Z u+86=128*b := by
    dsimp only [b]
    omega
  rw [E1] at Q
  have T : 81*b+29=256*s := by omega
  obtain ⟨t,E2,E3⟩ := frameMid b s T
  refine ⟨b,t,E1,E2,E3,?_⟩
  clear E Q T E2 E3
  omega
end MinYRecIngress167
